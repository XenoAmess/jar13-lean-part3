module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11155To11167
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11167To11179
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11179To11191
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11191To11203
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11203To11215
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11215To11227
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11227To11239
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11239To11251
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11251To11263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11263To11275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11275To11287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11287To11299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11299To11311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11311To11323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11323To11335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11335To11347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11347To11359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11359To11371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11371To11383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11383To11395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11395To11407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11407To11419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11419To11431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11431To11443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11443To11455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11455To11467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11467To11479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11479To11491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11491To11503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11503To11515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11515To11527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11527To11539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11539To11551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11551To11563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11563To11575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11575To11587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11587To11599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11599To11611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11611To11623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11623To11635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11635To11647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11647To11659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11659To11667

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover11155To11667

namespace Group000

def models : List (Nat × Rows) := [(2416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11155.rows), (17130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11156.rows), (757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11157.rows), (702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11158.rows), (11189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11159.rows), (11226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11160.rows), (11191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11161.rows), (11229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11162.rows), (11347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11163.rows), (11377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11164.rows), (390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11165.rows), (2198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11166.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11166.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(6264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11167.rows), (13295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11168.rows), (18094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11169.rows), (14333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11170.rows), (14357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11171.rows), (14419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11172.rows), (14422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11173.rows), (14424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11174.rows), (15135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11175.rows), (17950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11176.rows), (17963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11177.rows), (17975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11178.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11178.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(17983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11179.rows), (18048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11180.rows), (18049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11181.rows), (18067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11182.rows), (18076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11183.rows), (18089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11184.rows), (18107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11185.rows), (18108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11186.rows), (17951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11187.rows), (17952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11188.rows), (18053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11189.rows), (18068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11190.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11190.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(6062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11191.rows), (3694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11192.rows), (3901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11193.rows), (2922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11194.rows), (2926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11195.rows), (3957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11196.rows), (6193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11197.rows), (6195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11198.rows), (6235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11199.rows), (11779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11200.rows), (11782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11201.rows), (11803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11202.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11202.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(4187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11203.rows), (4490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11204.rows), (8614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11205.rows), (4786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11206.rows), (4810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11207.rows), (5364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11208.rows), (5457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11209.rows), (5594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11210.rows), (5607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11211.rows), (5616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11212.rows), (5664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11213.rows), (5724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11214.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11214.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(5795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11215.rows), (5804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11216.rows), (5872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11217.rows), (5912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11218.rows), (5968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11219.rows), (5998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11220.rows), (6000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11221.rows), (6013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11222.rows), (6038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11223.rows), (7319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11224.rows), (7373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11225.rows), (7377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11226.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11226.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(11818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11227.rows), (5673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11228.rows), (5677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11229.rows), (5786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11230.rows), (5801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11231.rows), (6070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11232.rows), (6073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11233.rows), (6423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11234.rows), (6593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11235.rows), (6955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11236.rows), (7607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11237.rows), (7650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11238.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11238.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(7772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11239.rows), (11931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11240.rows), (4008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11241.rows), (10052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11242.rows), (2151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11243.rows), (2824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11244.rows), (2860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11245.rows), (2885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11246.rows), (3197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11247.rows), (3977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11248.rows), (10718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11249.rows), (11526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11250.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(11531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11251.rows), (11656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11252.rows), (17989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11253.rows), (1762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11254.rows), (1767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11255.rows), (1819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11256.rows), (2900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11257.rows), (17849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11258.rows), (17865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11259.rows), (4676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11260.rows), (4723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11261.rows), (4762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11262.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(4806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11263.rows), (4949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11264.rows), (5279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11265.rows), (5551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11266.rows), (5554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11267.rows), (5722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11268.rows), (5810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11269.rows), (5924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11270.rows), (5926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11271.rows), (5937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11272.rows), (5946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11273.rows), (5947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11274.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(5949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11275.rows), (7213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11276.rows), (7217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11277.rows), (7322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11278.rows), (7375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11279.rows), (7430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11280.rows), (7442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11281.rows), (11281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11282.rows), (11520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11283.rows), (11533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11284.rows), (11537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11285.rows), (11618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11286.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(11666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11287.rows), (11668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11288.rows), (11806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11289.rows), (11826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11290.rows), (13746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11291.rows), (13783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11292.rows), (17944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11293.rows), (1812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11294.rows), (1813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11295.rows), (13481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11296.rows), (18022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11297.rows), (18041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11298.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(18044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11299.rows), (18061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11300.rows), (18093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11301.rows), (18103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11302.rows), (3386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11303.rows), (3527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11304.rows), (4687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11305.rows), (4773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11306.rows), (5256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11307.rows), (5618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11308.rows), (5633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11309.rows), (5726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11310.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(5729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11311.rows), (6304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11312.rows), (6582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11313.rows), (6586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11314.rows), (6775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11315.rows), (6797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11316.rows), (7300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11317.rows), (7613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11318.rows), (7637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11319.rows), (7773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11320.rows), (7811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11321.rows), (7937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11322.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(7942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11323.rows), (11472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11324.rows), (11546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11325.rows), (12122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11326.rows), (12151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11327.rows), (12175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11328.rows), (12299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11329.rows), (12424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11330.rows), (12446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11331.rows), (12487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11332.rows), (12533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11333.rows), (12540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11334.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(12601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11335.rows), (12825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11336.rows), (12998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11337.rows), (13030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11338.rows), (13673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11339.rows), (13688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11340.rows), (13861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11341.rows), (13905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11342.rows), (13961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11343.rows), (11925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11344.rows), (11937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11345.rows), (12237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11346.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(12600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11347.rows), (12616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11348.rows), (12617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11349.rows), (13652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11350.rows), (13973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11351.rows), (18051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11352.rows), (14023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11353.rows), (13985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11354.rows), (4007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11355.rows), (4570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11356.rows), (2346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11357.rows), (3794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11358.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(3972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11359.rows), (3993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11360.rows), (4511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11361.rows), (4522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11362.rows), (4584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11363.rows), (4602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11364.rows), (4612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11365.rows), (3570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11366.rows), (3873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11367.rows), (3277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11368.rows), (3874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11369.rows), (4360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11370.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(4382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11371.rows), (11776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11372.rows), (1763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11373.rows), (1820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11374.rows), (17203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11375.rows), (5179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11376.rows), (5768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11377.rows), (7189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11378.rows), (11829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11379.rows), (14043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11380.rows), (14728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11381.rows), (14802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11382.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(14858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11383.rows), (5128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11384.rows), (5576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11385.rows), (6947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11386.rows), (7762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11387.rows), (14002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11388.rows), (14048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11389.rows), (14050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11390.rows), (2208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11391.rows), (2213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11392.rows), (2287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11393.rows), (2316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11394.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(2103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11395.rows), (2288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11396.rows), (1811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11397.rows), (1808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11398.rows), (6032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11399.rows), (746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11400.rows), (1348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11401.rows), (4422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11402.rows), (15923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11403.rows), (15985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11404.rows), (15810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11405.rows), (3680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11406.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(3892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11407.rows), (4415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11408.rows), (2397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11409.rows), (4574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11410.rows), (18113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11411.rows), (5019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11412.rows), (12507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11413.rows), (12517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11414.rows), (17996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11415.rows), (17997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11416.rows), (2828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11417.rows), (7748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11418.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(7752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11419.rows), (11916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11420.rows), (12489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11421.rows), (12368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11422.rows), (12613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11423.rows), (6298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11424.rows), (8608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11425.rows), (6274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11426.rows), (2749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11427.rows), (4710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11428.rows), (5470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11429.rows), (5817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11430.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(5928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11431.rows), (5932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11432.rows), (5939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11433.rows), (5983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11434.rows), (6001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11435.rows), (11528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11436.rows), (11588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11437.rows), (11730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11438.rows), (11749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11439.rows), (4664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11440.rows), (6017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11441.rows), (6020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11442.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(6592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11443.rows), (11733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11444.rows), (12445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11445.rows), (12531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11446.rows), (12668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11447.rows), (17907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11448.rows), (5759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11449.rows), (6074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11450.rows), (11923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11451.rows), (12235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11452.rows), (12609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11453.rows), (12611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11454.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(13332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11455.rows), (8140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11456.rows), (2834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11457.rows), (2856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11458.rows), (2861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11459.rows), (10648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11460.rows), (4782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11461.rows), (6039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11462.rows), (7306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11463.rows), (7358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11464.rows), (7441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11465.rows), (7458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11466.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(10804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11467.rows), (2912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11468.rows), (12538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11469.rows), (12571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11470.rows), (3200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11471.rows), (5103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11472.rows), (4572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11473.rows), (7816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11474.rows), (7825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11475.rows), (10496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11476.rows), (11202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11477.rows), (13334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11478.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(17899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11479.rows), (2054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11480.rows), (2071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11481.rows), (2094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11482.rows), (6205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11483.rows), (1932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11484.rows), (1943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11485.rows), (1957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11486.rows), (1963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11487.rows), (2052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11488.rows), (2125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11489.rows), (2129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11490.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(2136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11491.rows), (2143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11492.rows), (2202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11493.rows), (2269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11494.rows), (2295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11495.rows), (2301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11496.rows), (9853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11497.rows), (83, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11498.rows), (214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11499.rows), (225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11500.rows), (230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11501.rows), (2663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11502.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(3715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11503.rows), (3736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11504.rows), (3766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11505.rows), (3824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11506.rows), (4029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11507.rows), (4080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11508.rows), (4271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11509.rows), (4277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11510.rows), (4291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11511.rows), (4530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11512.rows), (4542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11513.rows), (4547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11514.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(4555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11515.rows), (6159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11516.rows), (6162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11517.rows), (6288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11518.rows), (8522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11519.rows), (2064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11520.rows), (2167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11521.rows), (6245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11522.rows), (6262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11523.rows), (6266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11524.rows), (6267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11525.rows), (39, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11526.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(1836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11527.rows), (2388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11528.rows), (2399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11529.rows), (2453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11530.rows), (3019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11531.rows), (3579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11532.rows), (3805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11533.rows), (3815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11534.rows), (3925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11535.rows), (3961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11536.rows), (4062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11537.rows), (4064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11538.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(4071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11539.rows), (4184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11540.rows), (4229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11541.rows), (4282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11542.rows), (4292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11543.rows), (4441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11544.rows), (4468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11545.rows), (4512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11546.rows), (4525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11547.rows), (4591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11548.rows), (4615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11549.rows), (6194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11550.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(22, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11551.rows), (5432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11552.rows), (5439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11553.rows), (5505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11554.rows), (5506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11555.rows), (5587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11556.rows), (5650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11557.rows), (5655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11558.rows), (5658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11559.rows), (5781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11560.rows), (9425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11561.rows), (11228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11562.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(11379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11563.rows), (13813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11564.rows), (1856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11565.rows), (2394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11566.rows), (3205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11567.rows), (3340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11568.rows), (4013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11569.rows), (4239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11570.rows), (4246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11571.rows), (4465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11572.rows), (4476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11573.rows), (4598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11574.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(2528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11575.rows), (5307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11576.rows), (5342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11577.rows), (5494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11578.rows), (5498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11579.rows), (5686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11580.rows), (5806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11581.rows), (6046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11582.rows), (11438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11583.rows), (11512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11584.rows), (13864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11585.rows), (13923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11586.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(5690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11587.rows), (12196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11588.rows), (12556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11589.rows), (2341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11590.rows), (4431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11591.rows), (2411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11592.rows), (4170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11593.rows), (4910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11594.rows), (5472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11595.rows), (5715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11596.rows), (11617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11597.rows), (11764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11598.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(11612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11599.rows), (3678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11600.rows), (3696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11601.rows), (11517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11602.rows), (4744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11603.rows), (10536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11604.rows), (11523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11605.rows), (17360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11606.rows), (12544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11607.rows), (12574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11608.rows), (12448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11609.rows), (5914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11610.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(13585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11611.rows), (13599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11612.rows), (9888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11613.rows), (3470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11614.rows), (3654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11615.rows), (3689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11616.rows), (3725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11617.rows), (3862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11618.rows), (3890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11619.rows), (13517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11620.rows), (1919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11621.rows), (9790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11622.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(9804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11623.rows), (9904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11624.rows), (2647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11625.rows), (2661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11626.rows), (3031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11627.rows), (3291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11628.rows), (3902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11629.rows), (4140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11630.rows), (4172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11631.rows), (4369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11632.rows), (4383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11633.rows), (4384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11634.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(4394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11635.rows), (10489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11636.rows), (10492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11637.rows), (2122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11638.rows), (13306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11639.rows), (13307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11640.rows), (13318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11641.rows), (13278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11642.rows), (2657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11643.rows), (3100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11644.rows), (3520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11645.rows), (3896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11646.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(4144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11647.rows), (4162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11648.rows), (4164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11649.rows), (4171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11650.rows), (4358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11651.rows), (4362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11652.rows), (4397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11653.rows), (10009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11654.rows), (13404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11655.rows), (17401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11656.rows), (17427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11657.rows), (17892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11658.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(10838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11659.rows), (13252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11660.rows), (13524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11661.rows), (4992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11662.rows), (5056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11663.rows), (5117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11664.rows), (5295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11665.rows), (5435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11666.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11666.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover11155To11667

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
