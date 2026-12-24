module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07390To07402
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07402To07414
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07414To07426
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07426To07438
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07438To07450
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07450To07462
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07462To07474
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07474To07486
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07486To07498
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07498To07510
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07510To07522
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07522To07534
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07534To07546
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07546To07558
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07558To07570
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07570To07582
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07582To07594
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07594To07606
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07606To07618
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07618To07630
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07630To07642
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07642To07654
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07654To07666
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07666To07678
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07678To07690
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07690To07702
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07702To07714
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07714To07726
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07726To07738
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07738To07750
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07750To07762
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07762To07774
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07774To07786
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07786To07798
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07798To07810
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07810To07822
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07822To07834
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07834To07846
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07846To07858
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07858To07870
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07870To07882
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07882To07894
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07894To07902

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover07390To07902

namespace Group000

def models : List (Nat × Rows) := [(17730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07390.rows), (17778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07391.rows), (17783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07392.rows), (16559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07393.rows), (16907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07394.rows), (18873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07395.rows), (18924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07396.rows), (2516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07397.rows), (2518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07398.rows), (2521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07399.rows), (2522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07400.rows), (2523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07401.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07401.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(2525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07402.rows), (2529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07403.rows), (2551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07404.rows), (2552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07405.rows), (2554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07406.rows), (2556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07407.rows), (2560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07408.rows), (2562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07409.rows), (2567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07410.rows), (2614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07411.rows), (2617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07412.rows), (6334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07413.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07413.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(6354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07414.rows), (6355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07415.rows), (6376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07416.rows), (6406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07417.rows), (6409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07418.rows), (6427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07419.rows), (6465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07420.rows), (6505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07421.rows), (6539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07422.rows), (7001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07423.rows), (7002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07424.rows), (7137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07425.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07425.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(7563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07426.rows), (8004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07427.rows), (8007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07428.rows), (8015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07429.rows), (8024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07430.rows), (8028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07431.rows), (8051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07432.rows), (8061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07433.rows), (8070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07434.rows), (8148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07435.rows), (8218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07436.rows), (8252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07437.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07437.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(8253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07438.rows), (8325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07439.rows), (8384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07440.rows), (8392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07441.rows), (9172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07442.rows), (9222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07443.rows), (9269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07444.rows), (9281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07445.rows), (9297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07446.rows), (9302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07447.rows), (9371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07448.rows), (9373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07449.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07449.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(9377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07450.rows), (9417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07451.rows), (9501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07452.rows), (9502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07453.rows), (9503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07454.rows), (9505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07455.rows), (9507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07456.rows), (9512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07457.rows), (9522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07458.rows), (9524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07459.rows), (9525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07460.rows), (9595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07461.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07461.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(9597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07462.rows), (9598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07463.rows), (9599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07464.rows), (9601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07465.rows), (9612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07466.rows), (9615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07467.rows), (9622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07468.rows), (9744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07469.rows), (9746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07470.rows), (9747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07471.rows), (9762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07472.rows), (9964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07473.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07473.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(10050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07474.rows), (10072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07475.rows), (10126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07476.rows), (10137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07477.rows), (10336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07478.rows), (10502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07479.rows), (10568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07480.rows), (10573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07481.rows), (10575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07482.rows), (10587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07483.rows), (10592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07484.rows), (10652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07485.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07485.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(10871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07486.rows), (10891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07487.rows), (10975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07488.rows), (10993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07489.rows), (11016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07490.rows), (11018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07491.rows), (11132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07492.rows), (11240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07493.rows), (11254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07494.rows), (11256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07495.rows), (11268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07496.rows), (11315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07497.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07497.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(11874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07498.rows), (12340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07499.rows), (12642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07500.rows), (12680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07501.rows), (12718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07502.rows), (12774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07503.rows), (12779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07504.rows), (13339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07505.rows), (13345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07506.rows), (13354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07507.rows), (13365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07508.rows), (13383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07509.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07509.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(13389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07510.rows), (13405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07511.rows), (13412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07512.rows), (13492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07513.rows), (13609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07514.rows), (13612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07515.rows), (13613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07516.rows), (13616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07517.rows), (13617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07518.rows), (13637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07519.rows), (13656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07520.rows), (13657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07521.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07521.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(13661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07522.rows), (13665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07523.rows), (13670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07524.rows), (13679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07525.rows), (13700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07526.rows), (13731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07527.rows), (13734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07528.rows), (13774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07529.rows), (14164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07530.rows), (14166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07531.rows), (14169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07532.rows), (14174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07533.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07533.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(14175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07534.rows), (14198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07535.rows), (14200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07536.rows), (14202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07537.rows), (14203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07538.rows), (14204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07539.rows), (14207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07540.rows), (14224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07541.rows), (14225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07542.rows), (14226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07543.rows), (14229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07544.rows), (14242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07545.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07545.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(14244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07546.rows), (14246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07547.rows), (14247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07548.rows), (14257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07549.rows), (14264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07550.rows), (14265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07551.rows), (14266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07552.rows), (14268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07553.rows), (14269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07554.rows), (14270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07555.rows), (14298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07556.rows), (14299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07557.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07557.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(14300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07558.rows), (14302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07559.rows), (14303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07560.rows), (14305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07561.rows), (14307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07562.rows), (14308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07563.rows), (14309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07564.rows), (14312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07565.rows), (14317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07566.rows), (14334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07567.rows), (14337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07568.rows), (14340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07569.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07569.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(14358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07570.rows), (14359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07571.rows), (14361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07572.rows), (14363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07573.rows), (14373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07574.rows), (14374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07575.rows), (14376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07576.rows), (14381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07577.rows), (14391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07578.rows), (14394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07579.rows), (14396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07580.rows), (14425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07581.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07581.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(14426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07582.rows), (14428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07583.rows), (14516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07584.rows), (14555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07585.rows), (14739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07586.rows), (15165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07587.rows), (15237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07588.rows), (15244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07589.rows), (15310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07590.rows), (15337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07591.rows), (15902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07592.rows), (16122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07593.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07593.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(16185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07594.rows), (16416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07595.rows), (16431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07596.rows), (16451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07597.rows), (16468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07598.rows), (16515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07599.rows), (16564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07600.rows), (16667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07601.rows), (16672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07602.rows), (16715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07603.rows), (16903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07604.rows), (16914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07605.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07605.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(16920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07606.rows), (16936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07607.rows), (16945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07608.rows), (16959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07609.rows), (17066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07610.rows), (17126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07611.rows), (17127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07612.rows), (17217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07613.rows), (17335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07614.rows), (17776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07615.rows), (17782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07616.rows), (17800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07617.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07617.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(18024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07618.rows), (18056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07619.rows), (18132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07620.rows), (18137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07621.rows), (18138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07622.rows), (18156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07623.rows), (18157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07624.rows), (18158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07625.rows), (18162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07626.rows), (18166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07627.rows), (18174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07628.rows), (18175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07629.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07629.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(18223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07630.rows), (18291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07631.rows), (18372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07632.rows), (18611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07633.rows), (18623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07634.rows), (18627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07635.rows), (18648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07636.rows), (18784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07637.rows), (18863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07638.rows), (18899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07639.rows), (798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07640.rows), (18515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07641.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07641.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(16446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07642.rows), (15207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07643.rows), (16948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07644.rows), (18781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07645.rows), (9205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07646.rows), (6407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07647.rows), (6813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07648.rows), (7564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07649.rows), (7565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07650.rows), (7566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07651.rows), (8056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07652.rows), (8217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07653.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07653.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(8328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07654.rows), (9163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07655.rows), (9180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07656.rows), (9213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07657.rows), (9372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07658.rows), (9973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07659.rows), (10358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07660.rows), (10875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07661.rows), (10878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07662.rows), (10966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07663.rows), (11026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07664.rows), (11252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07665.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07665.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(12678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07666.rows), (12699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07667.rows), (12716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07668.rows), (12813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07669.rows), (13220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07670.rows), (13340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07671.rows), (13388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07672.rows), (13625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07673.rows), (13802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07674.rows), (13917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07675.rows), (14208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07676.rows), (14243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07677.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07677.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(14249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07678.rows), (17512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07679.rows), (18169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07680.rows), (18642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07681.rows), (1695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07682.rows), (1723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07683.rows), (1431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07684.rows), (17044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07685.rows), (17050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07686.rows), (17037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07687.rows), (16516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07688.rows), (16886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07689.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07689.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(18908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07690.rows), (10051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07691.rows), (10059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07692.rows), (10060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07693.rows), (10146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07694.rows), (10160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07695.rows), (15201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07696.rows), (15212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07697.rows), (15221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07698.rows), (15492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07699.rows), (16434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07700.rows), (16441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07701.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07701.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(16442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07702.rows), (16445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07703.rows), (16462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07704.rows), (16479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07705.rows), (16976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07706.rows), (16995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07707.rows), (17031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07708.rows), (17049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07709.rows), (17074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07710.rows), (17125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07711.rows), (18316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07712.rows), (18815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07713.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07713.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(1635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07714.rows), (951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07715.rows), (10338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07716.rows), (16030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07717.rows), (16117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07718.rows), (2496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07719.rows), (6325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07720.rows), (6392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07721.rows), (6597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07722.rows), (6598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07723.rows), (6600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07724.rows), (6697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07725.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07725.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(6698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07726.rows), (6699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07727.rows), (6700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07728.rows), (6702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07729.rows), (7000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07730.rows), (7004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07731.rows), (7138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07732.rows), (7286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07733.rows), (7731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07734.rows), (8026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07735.rows), (8032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07736.rows), (8050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07737.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07737.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(8209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07738.rows), (8210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07739.rows), (8211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07740.rows), (8212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07741.rows), (8215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07742.rows), (8216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07743.rows), (8219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07744.rows), (8249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07745.rows), (8250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07746.rows), (8251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07747.rows), (8255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07748.rows), (8256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07749.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07749.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(8258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07750.rows), (8259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07751.rows), (8295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07752.rows), (8296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07753.rows), (8299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07754.rows), (8324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07755.rows), (8330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07756.rows), (8332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07757.rows), (8334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07758.rows), (8382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07759.rows), (8509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07760.rows), (9008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07761.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07761.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(9111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07762.rows), (9168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07763.rows), (9207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07764.rows), (9263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07765.rows), (9264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07766.rows), (9365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07767.rows), (9367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07768.rows), (9954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07769.rows), (9961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07770.rows), (10230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07771.rows), (10273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07772.rows), (10355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07773.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07773.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(10555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07774.rows), (10558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07775.rows), (10561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07776.rows), (10610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07777.rows), (10662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07778.rows), (10733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07779.rows), (10862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07780.rows), (10864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07781.rows), (10955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07782.rows), (10977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07783.rows), (11011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07784.rows), (11072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07785.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07785.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(11239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07786.rows), (11249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07787.rows), (11386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07788.rows), (11391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07789.rows), (12675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07790.rows), (12676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07791.rows), (12715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07792.rows), (12736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07793.rows), (12777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07794.rows), (12838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07795.rows), (12841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07796.rows), (12937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07797.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07797.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(13159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07798.rows), (13378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07799.rows), (13538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07800.rows), (13604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07801.rows), (13730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07802.rows), (14633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07803.rows), (14664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07804.rows), (14684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07805.rows), (14688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07806.rows), (14703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07807.rows), (14853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07808.rows), (14957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07809.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07809.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(14982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07810.rows), (15012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07811.rows), (15028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07812.rows), (15724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07813.rows), (15757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07814.rows), (15927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07815.rows), (15928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07816.rows), (16017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07817.rows), (16047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07818.rows), (16388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07819.rows), (16390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07820.rows), (16638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07821.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07821.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(16664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07822.rows), (16665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07823.rows), (16707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07824.rows), (16775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07825.rows), (17173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07826.rows), (17209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07827.rows), (17239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07828.rows), (17326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07829.rows), (17548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07830.rows), (17666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07831.rows), (17704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07832.rows), (18272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07833.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07833.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(18277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07834.rows), (18284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07835.rows), (18296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07836.rows), (18309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07837.rows), (18620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07838.rows), (18727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07839.rows), (18734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07840.rows), (18736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07841.rows), (16480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07842.rows), (17052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07843.rows), (16466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07844.rows), (17777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07845.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07845.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(2414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07846.rows), (16264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07847.rows), (15238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07848.rows), (1080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07849.rows), (1159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07850.rows), (1251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07851.rows), (420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07852.rows), (908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07853.rows), (913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07854.rows), (928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07855.rows), (1011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07856.rows), (1176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07857.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07857.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(1183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07858.rows), (1511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07859.rows), (1632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07860.rows), (1636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07861.rows), (502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07862.rows), (1315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07863.rows), (1507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07864.rows), (1513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07865.rows), (16435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07866.rows), (16881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07867.rows), (18860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07868.rows), (18880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07869.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07869.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(16263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07870.rows), (16436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07871.rows), (18922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07872.rows), (2499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07873.rows), (7567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07874.rows), (8326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07875.rows), (8327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07876.rows), (8985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07877.rows), (8989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07878.rows), (9036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07879.rows), (9135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07880.rows), (10135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07881.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07881.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(13635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07882.rows), (14734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07883.rows), (15023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07884.rows), (15063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07885.rows), (15191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07886.rows), (15488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07887.rows), (15514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07888.rows), (16065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07889.rows), (16262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07890.rows), (16374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07891.rows), (16393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07892.rows), (16406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07893.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07893.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(16408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07894.rows), (16411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07895.rows), (16430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07896.rows), (16461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07897.rows), (16932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07898.rows), (16994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07899.rows), (16998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07900.rows), (17090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07901.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07901.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover07390To07902

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
