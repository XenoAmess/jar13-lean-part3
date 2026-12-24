module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04369To04381
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04381To04393
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04393To04405
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04405To04417
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04417To04429
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04429To04441
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04441To04453
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04453To04465
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04465To04477
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04477To04489
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04489To04501
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04501To04513
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04513To04525
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04525To04537
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04537To04549
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04549To04561
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04561To04573
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04573To04585
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04585To04597
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04597To04609
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04609To04621
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04621To04633
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04633To04645
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04645To04657
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04657To04669
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04669To04681
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04681To04693
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04693To04705
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04705To04717
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04717To04729
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04729To04741
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04741To04753
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04753To04765
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04765To04777
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04777To04789
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04789To04801
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04801To04813
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04813To04825
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04825To04837
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04837To04849
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04849To04861
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04861To04873
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04873To04881

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover04369To04881

namespace Group000

def models : List (Nat × Rows) := [(8508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04369.rows), (15052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04370.rows), (9575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04371.rows), (9831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04372.rows), (9957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04373.rows), (9967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04374.rows), (11394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04375.rows), (13298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04376.rows), (13576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04377.rows), (14777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04378.rows), (15003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04379.rows), (15038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04380.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04380.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(15336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04381.rows), (15941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04382.rows), (18144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04383.rows), (18270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04384.rows), (4168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04385.rows), (4248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04386.rows), (1758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04387.rows), (1810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04388.rows), (2770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04389.rows), (2772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04390.rows), (2866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04391.rows), (2867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04392.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04392.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(2870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04393.rows), (2874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04394.rows), (2882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04395.rows), (3012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04396.rows), (3017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04397.rows), (3020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04398.rows), (3023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04399.rows), (3029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04400.rows), (3147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04401.rows), (3153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04402.rows), (3176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04403.rows), (3179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04404.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04404.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(3191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04405.rows), (3198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04406.rows), (3301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04407.rows), (3303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04408.rows), (3304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04409.rows), (3355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04410.rows), (3366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04411.rows), (3393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04412.rows), (3518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04413.rows), (3519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04414.rows), (3548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04415.rows), (3565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04416.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04416.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(3568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04417.rows), (3583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04418.rows), (3683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04419.rows), (3727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04420.rows), (3755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04421.rows), (3768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04422.rows), (3770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04423.rows), (3774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04424.rows), (3883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04425.rows), (3924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04426.rows), (3926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04427.rows), (3958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04428.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04428.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(4026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04429.rows), (4046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04430.rows), (4058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04431.rows), (4067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04432.rows), (4081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04433.rows), (4169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04434.rows), (4225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04435.rows), (4232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04436.rows), (4233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04437.rows), (4243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04438.rows), (4249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04439.rows), (4350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04440.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04440.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(4414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04441.rows), (4461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04442.rows), (4479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04443.rows), (4494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04444.rows), (4497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04445.rows), (4513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04446.rows), (4693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04447.rows), (4798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04448.rows), (4800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04449.rows), (4838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04450.rows), (4870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04451.rows), (4877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04452.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04452.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(4921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04453.rows), (4950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04454.rows), (4966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04455.rows), (4970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04456.rows), (4974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04457.rows), (4975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04458.rows), (4980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04459.rows), (4983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04460.rows), (4991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04461.rows), (4993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04462.rows), (4996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04463.rows), (5007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04464.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04464.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(5022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04465.rows), (5025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04466.rows), (5026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04467.rows), (5039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04468.rows), (5055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04469.rows), (5078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04470.rows), (5082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04471.rows), (5095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04472.rows), (5100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04473.rows), (5104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04474.rows), (5105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04475.rows), (5106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04476.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04476.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(5111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04477.rows), (5115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04478.rows), (5121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04479.rows), (5129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04480.rows), (5150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04481.rows), (5159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04482.rows), (5186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04483.rows), (5187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04484.rows), (5190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04485.rows), (5200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04486.rows), (5212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04487.rows), (5291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04488.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04488.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(5317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04489.rows), (5340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04490.rows), (5351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04491.rows), (5427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04492.rows), (5433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04493.rows), (5445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04494.rows), (5479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04495.rows), (5483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04496.rows), (5488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04497.rows), (5492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04498.rows), (5503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04499.rows), (5577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04500.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04500.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(5578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04501.rows), (5581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04502.rows), (5634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04503.rows), (5641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04504.rows), (5646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04505.rows), (5711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04506.rows), (5733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04507.rows), (5747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04508.rows), (5774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04509.rows), (5788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04510.rows), (5832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04511.rows), (5839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04512.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04512.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(5846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04513.rows), (5856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04514.rows), (5875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04515.rows), (5899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04516.rows), (6115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04517.rows), (6116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04518.rows), (6118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04519.rows), (6119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04520.rows), (6122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04521.rows), (6126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04522.rows), (6127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04523.rows), (6130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04524.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04524.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(6133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04525.rows), (6139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04526.rows), (6146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04527.rows), (6149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04528.rows), (6167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04529.rows), (6170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04530.rows), (6178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04531.rows), (6198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04532.rows), (6224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04533.rows), (6230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04534.rows), (6868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04535.rows), (7871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04536.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04536.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(7955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04537.rows), (7970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04538.rows), (11485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04539.rows), (11490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04540.rows), (11493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04541.rows), (11507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04542.rows), (11557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04543.rows), (11578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04544.rows), (11582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04545.rows), (11630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04546.rows), (11641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04547.rows), (11673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04548.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04548.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(11675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04549.rows), (11706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04550.rows), (11708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04551.rows), (11710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04552.rows), (11720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04553.rows), (11737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04554.rows), (11739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04555.rows), (11755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04556.rows), (11759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04557.rows), (11761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04558.rows), (11763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04559.rows), (11790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04560.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04560.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(11792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04561.rows), (11794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04562.rows), (11809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04563.rows), (11888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04564.rows), (12022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04565.rows), (12460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04566.rows), (12466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04567.rows), (17851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04568.rows), (17891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04569.rows), (8981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04570.rows), (9950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04571.rows), (9832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04572.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04572.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(8128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04573.rows), (8129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04574.rows), (9951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04575.rows), (13338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04576.rows), (16040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04577.rows), (17083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04578.rows), (14494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04579.rows), (15607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04580.rows), (15832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04581.rows), (15865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04582.rows), (16776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04583.rows), (8725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04584.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04584.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(12773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04585.rows), (14967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04586.rows), (16136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04587.rows), (2503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04588.rows), (6371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04589.rows), (6450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04590.rows), (8021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04591.rows), (8113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04592.rows), (8146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04593.rows), (8151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04594.rows), (8155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04595.rows), (8245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04596.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04596.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(8247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04597.rows), (8321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04598.rows), (8444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04599.rows), (8506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04600.rows), (8580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04601.rows), (8581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04602.rows), (8582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04603.rows), (8890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04604.rows), (8900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04605.rows), (8901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04606.rows), (8923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04607.rows), (8929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04608.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04608.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(8930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04609.rows), (8931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04610.rows), (8933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04611.rows), (8970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04612.rows), (8976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04613.rows), (8977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04614.rows), (8980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04615.rows), (9021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04616.rows), (9027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04617.rows), (9072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04618.rows), (9077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04619.rows), (9088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04620.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04620.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(9093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04621.rows), (9106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04622.rows), (9133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04623.rows), (9197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04624.rows), (9198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04625.rows), (9225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04626.rows), (9313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04627.rows), (9437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04628.rows), (9477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04629.rows), (9573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04630.rows), (9675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04631.rows), (9719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04632.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04632.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(9720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04633.rows), (10217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04634.rows), (10268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04635.rows), (10296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04636.rows), (10317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04637.rows), (10380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04638.rows), (10660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04639.rows), (10730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04640.rows), (10731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04641.rows), (11070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04642.rows), (11384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04643.rows), (12673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04644.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04644.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(13099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04645.rows), (13102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04646.rows), (13104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04647.rows), (13361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04648.rows), (13602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04649.rows), (13967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04650.rows), (14233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04651.rows), (14280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04652.rows), (14324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04653.rows), (14481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04654.rows), (14492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04655.rows), (14510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04656.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04656.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(14513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04657.rows), (14529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04658.rows), (14541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04659.rows), (14548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04660.rows), (14550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04661.rows), (14552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04662.rows), (14558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04663.rows), (14560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04664.rows), (14602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04665.rows), (14628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04666.rows), (14629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04667.rows), (14646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04668.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04668.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(14666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04669.rows), (14678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04670.rows), (14681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04671.rows), (14696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04672.rows), (14704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04673.rows), (14732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04674.rows), (14751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04675.rows), (14766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04676.rows), (14770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04677.rows), (14790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04678.rows), (14812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04679.rows), (14890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04680.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04680.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(14903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04681.rows), (14904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04682.rows), (14929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04683.rows), (14961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04684.rows), (14966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04685.rows), (14972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04686.rows), (14991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04687.rows), (14992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04688.rows), (14996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04689.rows), (15000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04690.rows), (15030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04691.rows), (15043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04692.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04692.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(15049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04693.rows), (15067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04694.rows), (15294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04695.rows), (15375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04696.rows), (15398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04697.rows), (15419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04698.rows), (15596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04699.rows), (15599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04700.rows), (15661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04701.rows), (15664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04702.rows), (15691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04703.rows), (15720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04704.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04704.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(15723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04705.rows), (15739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04706.rows), (15742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04707.rows), (15936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04708.rows), (15937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04709.rows), (15949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04710.rows), (15970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04711.rows), (16024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04712.rows), (16081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04713.rows), (16133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04714.rows), (16632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04715.rows), (16686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04716.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04716.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(16691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04717.rows), (16774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04718.rows), (17154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04719.rows), (17160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04720.rows), (17161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04721.rows), (17458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04722.rows), (17488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04723.rows), (17504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04724.rows), (17539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04725.rows), (17547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04726.rows), (17653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04727.rows), (17670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04728.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04728.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(17699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04729.rows), (17708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04730.rows), (18123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04731.rows), (18427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04732.rows), (18582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04733.rows), (18599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04734.rows), (18762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04735.rows), (18831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04736.rows), (18838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04737.rows), (18839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04738.rows), (18854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04739.rows), (3960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04740.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04740.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(1764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04741.rows), (1807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04742.rows), (2853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04743.rows), (3010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04744.rows), (3026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04745.rows), (3223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04746.rows), (3236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04747.rows), (3307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04748.rows), (3325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04749.rows), (3509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04750.rows), (3563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04751.rows), (3584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04752.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04752.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(3671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04753.rows), (3762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04754.rows), (3771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04755.rows), (3811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04756.rows), (3812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04757.rows), (3938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04758.rows), (4010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04759.rows), (4017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04760.rows), (4035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04761.rows), (4037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04762.rows), (4047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04763.rows), (4206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04764.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04764.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(4213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04765.rows), (4228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04766.rows), (4231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04767.rows), (4238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04768.rows), (4242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04769.rows), (4253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04770.rows), (4267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04771.rows), (4281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04772.rows), (4352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04773.rows), (4396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04774.rows), (4470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04775.rows), (4491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04776.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04776.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(5167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04777.rows), (5308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04778.rows), (5378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04779.rows), (5490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04780.rows), (5514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04781.rows), (5638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04782.rows), (5654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04783.rows), (5680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04784.rows), (6132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04785.rows), (6153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04786.rows), (6312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04787.rows), (6728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04788.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04788.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(6748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04789.rows), (7544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04790.rows), (7862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04791.rows), (7863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04792.rows), (7864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04793.rows), (7968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04794.rows), (8303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04795.rows), (12312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04796.rows), (17837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04797.rows), (17875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04798.rows), (17904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04799.rows), (18848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04800.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04800.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(8585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04801.rows), (15044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04802.rows), (9107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04803.rows), (14847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04804.rows), (8507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04805.rows), (16125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04806.rows), (8175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04807.rows), (16105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04808.rows), (16752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04809.rows), (8078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04810.rows), (8090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04811.rows), (8114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04812.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04812.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(9238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04813.rows), (10557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04814.rows), (13116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04815.rows), (13966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04816.rows), (14139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04817.rows), (14559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04818.rows), (14849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04819.rows), (14924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04820.rows), (15022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04821.rows), (15621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04822.rows), (15792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04823.rows), (16027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04824.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04824.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(16055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04825.rows), (17496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04826.rows), (9016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04827.rows), (9834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04828.rows), (9833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04829.rows), (3232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04830.rows), (15129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04831.rows), (15788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04832.rows), (15859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04833.rows), (16628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04834.rows), (14621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04835.rows), (15609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04836.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04836.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(16708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04837.rows), (15573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04838.rows), (1726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04839.rows), (1727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04840.rows), (1729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04841.rows), (1751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04842.rows), (1752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04843.rows), (1760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04844.rows), (2766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04845.rows), (2847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04846.rows), (2883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04847.rows), (2893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04848.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04848.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(2899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04849.rows), (3022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04850.rows), (3049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04851.rows), (3051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04852.rows), (3052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04853.rows), (3146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04854.rows), (3156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04855.rows), (3165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04856.rows), (3170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04857.rows), (3171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04858.rows), (3172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04859.rows), (3177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04860.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04860.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(3181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04861.rows), (3188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04862.rows), (3190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04863.rows), (3204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04864.rows), (3210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04865.rows), (3211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04866.rows), (3213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04867.rows), (3214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04868.rows), (3221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04869.rows), (3225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04870.rows), (3226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04871.rows), (3230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04872.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04872.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(3233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04873.rows), (3235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04874.rows), (3237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04875.rows), (3238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04876.rows), (3240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04877.rows), (3330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04878.rows), (3332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04879.rows), (3339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04880.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04880.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover04369To04881

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
