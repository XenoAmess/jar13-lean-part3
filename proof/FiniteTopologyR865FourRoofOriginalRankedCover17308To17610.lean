module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17308To17320
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17320To17332
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17332To17344
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17344To17356
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17356To17368
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17368To17380
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17380To17392
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17392To17404
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17404To17416
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17416To17428
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17428To17440
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17440To17452
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17452To17464
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17464To17476
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17476To17488
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17488To17500
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17500To17512
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17512To17524
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17524To17536
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17536To17548
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17548To17560
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17560To17572
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17572To17584
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17584To17596
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17596To17608
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17608To17610

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover17308To17610

namespace Group000

def models : List (Nat × Rows) := [(17736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17308.rows), (15779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17309.rows), (17751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17310.rows), (15721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17311.rows), (12993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17312.rows), (16168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17313.rows), (18602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17314.rows), (9330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17315.rows), (8379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17316.rows), (10381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17317.rows), (14475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17318.rows), (10357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17319.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17319.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(15790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17320.rows), (15862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17321.rows), (14591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17322.rows), (16210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17323.rows), (17601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17324.rows), (18487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17325.rows), (18442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17326.rows), (18265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17327.rows), (18279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17328.rows), (18706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17329.rows), (16704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17330.rows), (16771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17331.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17331.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(18449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17332.rows), (14659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17333.rows), (16000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17334.rows), (10202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17335.rows), (15639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17336.rows), (16627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17337.rows), (16687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17338.rows), (16746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17339.rows), (16169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17340.rows), (14760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17341.rows), (14807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17342.rows), (15211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17343.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17343.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(17784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17344.rows), (10307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17345.rows), (17362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17346.rows), (14496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17347.rows), (13606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17348.rows), (15673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17349.rows), (14920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17350.rows), (18407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17351.rows), (17756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17352.rows), (18216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17353.rows), (18429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17354.rows), (18614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17355.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17355.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(18185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17356.rows), (18215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17357.rows), (14397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17358.rows), (11084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17359.rows), (11251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17360.rows), (14379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17361.rows), (11079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17362.rows), (11246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17363.rows), (18485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17364.rows), (10509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17365.rows), (10514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17366.rows), (14976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17367.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17367.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(18832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17368.rows), (18842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17369.rows), (10335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17370.rows), (10415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17371.rows), (15426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17372.rows), (17570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17373.rows), (17591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17374.rows), (14100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17375.rows), (16521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17376.rows), (17754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17377.rows), (17489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17378.rows), (8904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17379.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17379.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(14891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17380.rows), (14596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17381.rows), (18436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17382.rows), (18447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17383.rows), (18591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17384.rows), (10372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17385.rows), (17493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17386.rows), (15628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17387.rows), (14686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17388.rows), (16685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17389.rows), (16744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17390.rows), (18331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17391.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17391.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(17786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17392.rows), (15804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17393.rows), (16963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17394.rows), (13158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17395.rows), (16586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17396.rows), (10442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17397.rows), (9035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17398.rows), (13230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17399.rows), (10278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17400.rows), (16019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17401.rows), (16758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17402.rows), (15245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17403.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17403.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(15262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17404.rows), (15311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17405.rows), (15339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17406.rows), (17112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17407.rows), (15663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17408.rows), (14642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17409.rows), (14984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17410.rows), (15566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17411.rows), (14705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17412.rows), (17683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17413.rows), (18610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17414.rows), (11207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17415.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17415.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(10103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17416.rows), (10175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17417.rows), (10150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17418.rows), (16258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17419.rows), (18780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17420.rows), (18769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17421.rows), (14532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17422.rows), (15430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17423.rows), (15445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17424.rows), (15473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17425.rows), (15866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17426.rows), (18649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17427.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17427.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(15362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17428.rows), (9830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17429.rows), (11071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17430.rows), (11238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17431.rows), (9577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17432.rows), (18835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17433.rows), (16495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17434.rows), (14281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17435.rows), (18336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17436.rows), (16175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17437.rows), (8868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17438.rows), (8898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17439.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17439.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(10345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17440.rows), (15598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17441.rows), (8964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17442.rows), (13115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17443.rows), (16833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17444.rows), (15818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17445.rows), (16847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17446.rows), (17744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17447.rows), (14534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17448.rows), (15622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17449.rows), (15701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17450.rows), (16682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17451.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17451.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(16738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17452.rows), (17627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17453.rows), (18545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17454.rows), (15016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17455.rows), (15274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17456.rows), (18580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17457.rows), (16139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17458.rows), (16091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17459.rows), (8955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17460.rows), (13182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17461.rows), (15658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17462.rows), (16490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17463.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17463.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(17735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17464.rows), (15700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17465.rows), (15614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17466.rows), (18576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17467.rows), (9025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17468.rows), (9028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17469.rows), (15127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17470.rows), (16094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17471.rows), (16142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17472.rows), (15458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17473.rows), (16205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17474.rows), (8132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17475.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17475.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(17791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17476.rows), (17036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17477.rows), (9159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17478.rows), (16960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17479.rows), (15198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17480.rows), (15256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17481.rows), (15306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17482.rows), (15332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17483.rows), (16933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17484.rows), (16955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17485.rows), (17480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17486.rows), (17710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17487.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17487.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(12943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17488.rows), (10347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17489.rows), (14530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17490.rows), (18534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17491.rows), (16585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17492.rows), (16643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17493.rows), (14749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17494.rows), (16679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17495.rows), (18129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17496.rows), (15223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17497.rows), (15228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17498.rows), (15278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17499.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17499.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(15284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17500.rows), (18322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17501.rows), (16219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17502.rows), (16191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17503.rows), (14639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17504.rows), (13178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17505.rows), (16896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17506.rows), (14478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17507.rows), (15087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17508.rows), (15128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17509.rows), (16074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17510.rows), (16095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17511.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17511.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(16131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17512.rows), (16143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17513.rows), (15164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17514.rows), (18914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17515.rows), (10102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17516.rows), (18502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17517.rows), (14488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17518.rows), (18869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17519.rows), (16544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17520.rows), (15448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17521.rows), (15150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17522.rows), (15477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17523.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17523.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(16173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17524.rows), (16898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17525.rows), (16785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17526.rows), (10476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17527.rows), (14650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17528.rows), (18220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17529.rows), (11396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17530.rows), (18752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17531.rows), (14949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17532.rows), (17329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17533.rows), (18332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17534.rows), (13401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17535.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17535.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(15908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17536.rows), (15807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17537.rows), (15887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17538.rows), (10301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17539.rows), (15093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17540.rows), (14973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17541.rows), (15031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17542.rows), (16834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17543.rows), (13169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17544.rows), (10279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17545.rows), (18802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17546.rows), (8895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17547.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17547.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(18011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17548.rows), (10298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17549.rows), (10388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17550.rows), (16194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17551.rows), (14647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17552.rows), (17780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17553.rows), (18909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17554.rows), (16199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17555.rows), (17726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17556.rows), (17804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17557.rows), (16229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17558.rows), (16241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17559.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17559.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(16245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17560.rows), (13534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17561.rows), (17998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17562.rows), (16951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17563.rows), (15728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17564.rows), (13073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17565.rows), (13077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17566.rows), (15555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17567.rows), (17765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17568.rows), (10401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17569.rows), (15046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17570.rows), (14747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17571.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17571.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(15126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17572.rows), (14623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17573.rows), (14744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17574.rows), (14805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17575.rows), (17487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17576.rows), (17411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17577.rows), (16917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17578.rows), (8953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17579.rows), (18507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17580.rows), (18536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17581.rows), (18509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17582.rows), (13544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17583.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17583.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(17678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17584.rows), (18348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17585.rows), (18583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17586.rows), (13771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17587.rows), (13907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17588.rows), (17055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17589.rows), (15199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17590.rows), (14103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17591.rows), (13072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17592.rows), (16200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17593.rows), (16590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17594.rows), (15248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17595.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17595.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(15315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17596.rows), (18365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17597.rows), (10108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17598.rows), (10156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17599.rows), (10157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17600.rows), (10164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17601.rows), (10165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17602.rows), (10178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17603.rows), (14698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17604.rows), (15583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17605.rows), (10181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17606.rows), (18420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17607.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17607.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(17582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17608.rows), (18333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17609.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17609.first_cover

end Group025

def models : List (Nat × Rows) := ((((Group000.models ++ (Group001.models ++ Group002.models)) ++ (Group003.models ++ (Group004.models ++ Group005.models))) ++ ((Group006.models ++ (Group007.models ++ Group008.models)) ++ ((Group009.models ++ Group010.models) ++ (Group011.models ++ Group012.models)))) ++ (((Group013.models ++ (Group014.models ++ Group015.models)) ++ (Group016.models ++ (Group017.models ++ Group018.models))) ++ ((Group019.models ++ (Group020.models ++ Group021.models)) ++ ((Group022.models ++ Group023.models) ++ (Group024.models ++ Group025.models)))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions (DispositionBank.append Group001.dispositions Group002.dispositions)) (DispositionBank.append Group003.dispositions (DispositionBank.append Group004.dispositions Group005.dispositions))) (DispositionBank.append (DispositionBank.append Group006.dispositions (DispositionBank.append Group007.dispositions Group008.dispositions)) (DispositionBank.append (DispositionBank.append Group009.dispositions Group010.dispositions) (DispositionBank.append Group011.dispositions Group012.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group013.dispositions (DispositionBank.append Group014.dispositions Group015.dispositions)) (DispositionBank.append Group016.dispositions (DispositionBank.append Group017.dispositions Group018.dispositions))) (DispositionBank.append (DispositionBank.append Group019.dispositions (DispositionBank.append Group020.dispositions Group021.dispositions)) (DispositionBank.append (DispositionBank.append Group022.dispositions Group023.dispositions) (DispositionBank.append Group024.dispositions Group025.dispositions)))))

theorem count : models.length = 302 := rfl

#print axioms complete
#print axioms count
end RankedCover17308To17610

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
