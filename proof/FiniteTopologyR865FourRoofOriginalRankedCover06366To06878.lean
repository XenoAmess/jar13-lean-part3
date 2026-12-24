module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06366To06378
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06378To06390
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06390To06402
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06402To06414
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06414To06426
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06426To06438
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06438To06450
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06450To06462
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06462To06474
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06474To06486
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06486To06498
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06498To06510
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06510To06522
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06522To06534
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06534To06546
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06546To06558
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06558To06570
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06570To06582
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06582To06594
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06594To06606
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06606To06618
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06618To06630
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06630To06642
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06642To06654
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06654To06666
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06666To06678
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06678To06690
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06690To06702
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06702To06714
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06714To06726
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06726To06738
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06738To06750
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06750To06762
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06762To06774
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06774To06786
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06786To06798
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06798To06810
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06810To06822
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06822To06834
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06834To06846
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06846To06858
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06858To06870
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06870To06878

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover06366To06878

namespace Group000

def models : List (Nat × Rows) := [(11868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06366.rows), (11869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06367.rows), (11883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06368.rows), (11893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06369.rows), (11966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06370.rows), (11974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06371.rows), (12016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06372.rows), (12090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06373.rows), (12268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06374.rows), (12463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06375.rows), (12685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06376.rows), (12750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06377.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06377.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(12795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06378.rows), (12799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06379.rows), (12801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06380.rows), (12803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06381.rows), (12827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06382.rows), (12835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06383.rows), (12860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06384.rows), (12862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06385.rows), (12864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06386.rows), (12911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06387.rows), (12912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06388.rows), (12961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06389.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06389.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(12963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06390.rows), (12967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06391.rows), (12971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06392.rows), (12974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06393.rows), (12984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06394.rows), (13043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06395.rows), (13322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06396.rows), (13371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06397.rows), (13373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06398.rows), (13553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06399.rows), (13614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06400.rows), (13697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06401.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06401.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(13733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06402.rows), (13754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06403.rows), (13760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06404.rows), (13769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06405.rows), (13823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06406.rows), (13825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06407.rows), (13830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06408.rows), (13884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06409.rows), (13886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06410.rows), (13940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06411.rows), (13943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06412.rows), (13948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06413.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06413.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(13952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06414.rows), (13992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06415.rows), (14024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06416.rows), (14388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06417.rows), (14434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06418.rows), (14470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06419.rows), (14474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06420.rows), (14543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06421.rows), (14556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06422.rows), (14564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06423.rows), (14595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06424.rows), (14617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06425.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06425.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(14673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06426.rows), (15193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06427.rows), (15219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06428.rows), (15276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06429.rows), (15286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06430.rows), (15331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06431.rows), (15343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06432.rows), (15359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06433.rows), (15385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06434.rows), (15393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06435.rows), (15400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06436.rows), (15401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06437.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06437.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(15409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06438.rows), (15422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06439.rows), (15427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06440.rows), (15429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06441.rows), (15550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06442.rows), (15568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06443.rows), (15822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06444.rows), (15931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06445.rows), (16379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06446.rows), (16470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06447.rows), (16472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06448.rows), (16505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06449.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06449.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(16507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06450.rows), (16517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06451.rows), (16529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06452.rows), (16614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06453.rows), (16622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06454.rows), (16673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06455.rows), (16802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06456.rows), (16804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06457.rows), (16813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06458.rows), (16814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06459.rows), (16822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06460.rows), (16837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06461.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06461.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(16846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06462.rows), (16908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06463.rows), (16909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06464.rows), (17064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06465.rows), (17067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06466.rows), (17198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06467.rows), (17235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06468.rows), (17615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06469.rows), (17835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06470.rows), (17925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06471.rows), (17930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06472.rows), (17934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06473.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06473.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(17956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06474.rows), (17959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06475.rows), (17977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06476.rows), (18015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06477.rows), (18020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06478.rows), (18023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06479.rows), (18025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06480.rows), (18030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06481.rows), (18057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06482.rows), (18062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06483.rows), (18069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06484.rows), (18071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06485.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06485.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(18319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06486.rows), (18334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06487.rows), (18361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06488.rows), (18387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06489.rows), (18402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06490.rows), (18671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06491.rows), (18749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06492.rows), (18866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06493.rows), (4616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06494.rows), (1394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06495.rows), (1555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06496.rows), (1396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06497.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06497.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(8828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06498.rows), (15567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06499.rows), (17104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06500.rows), (18423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06501.rows), (8098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06502.rows), (10116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06503.rows), (10136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06504.rows), (15554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06505.rows), (15585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06506.rows), (16330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06507.rows), (2540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06508.rows), (2579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06509.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06509.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(2586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06510.rows), (2691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06511.rows), (2693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06512.rows), (2695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06513.rows), (2722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06514.rows), (2775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06515.rows), (2777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06516.rows), (2779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06517.rows), (2791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06518.rows), (2837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06519.rows), (2839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06520.rows), (3598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06521.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06521.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(3607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06522.rows), (3843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06523.rows), (3844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06524.rows), (4104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06525.rows), (4105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06526.rows), (4112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06527.rows), (4322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06528.rows), (6104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06529.rows), (6637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06530.rows), (6820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06531.rows), (6954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06532.rows), (7205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06533.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06533.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(8223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06534.rows), (8397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06535.rows), (8481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06536.rows), (8484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06537.rows), (8537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06538.rows), (8544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06539.rows), (8547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06540.rows), (8617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06541.rows), (8619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06542.rows), (8620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06543.rows), (8624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06544.rows), (8692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06545.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06545.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(8757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06546.rows), (8759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06547.rows), (8792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06548.rows), (10038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06549.rows), (11443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06550.rows), (12748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06551.rows), (12752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06552.rows), (12782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06553.rows), (12859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06554.rows), (12885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06555.rows), (12914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06556.rows), (12926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06557.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06557.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(12928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06558.rows), (12958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06559.rows), (12959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06560.rows), (12964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06561.rows), (13038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06562.rows), (13611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06563.rows), (13903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06564.rows), (13936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06565.rows), (13938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06566.rows), (13939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06567.rows), (13946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06568.rows), (13953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06569.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06569.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(13986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06570.rows), (13989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06571.rows), (14028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06572.rows), (14032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06573.rows), (14392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06574.rows), (14897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06575.rows), (18074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06576.rows), (18226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06577.rows), (17077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06578.rows), (14471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06579.rows), (16485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06580.rows), (17054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06581.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06581.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(17059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06582.rows), (16493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06583.rows), (17793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06584.rows), (15562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06585.rows), (16265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06586.rows), (8102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06587.rows), (1853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06588.rows), (3006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06589.rows), (8097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06590.rows), (8815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06591.rows), (10121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06592.rows), (10132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06593.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06593.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(10133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06594.rows), (10145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06595.rows), (14075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06596.rows), (14088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06597.rows), (14522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06598.rows), (15174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06599.rows), (15184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06600.rows), (15216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06601.rows), (15240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06602.rows), (15255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06603.rows), (15264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06604.rows), (15270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06605.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06605.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(15275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06606.rows), (15280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06607.rows), (15293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06608.rows), (15300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06609.rows), (15305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06610.rows), (15321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06611.rows), (15342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06612.rows), (15353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06613.rows), (15361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06614.rows), (15365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06615.rows), (15384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06616.rows), (15407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06617.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06617.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(15416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06618.rows), (15502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06619.rows), (15540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06620.rows), (15558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06621.rows), (15589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06622.rows), (15636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06623.rows), (16166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06624.rows), (16180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06625.rows), (16222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06626.rows), (16349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06627.rows), (16444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06628.rows), (16456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06629.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06629.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(16464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06630.rows), (16508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06631.rows), (16522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06632.rows), (16546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06633.rows), (16604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06634.rows), (16613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06635.rows), (16674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06636.rows), (16726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06637.rows), (16824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06638.rows), (16856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06639.rows), (16857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06640.rows), (16915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06641.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06641.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(16973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06642.rows), (17069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06643.rows), (17076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06644.rows), (18496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06645.rows), (18674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06646.rows), (1179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06647.rows), (1292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06648.rows), (1294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06649.rows), (9275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06650.rows), (2537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06651.rows), (2538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06652.rows), (2539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06653.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06653.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(2544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06654.rows), (2545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06655.rows), (2565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06656.rows), (2576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06657.rows), (2577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06658.rows), (2582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06659.rows), (2592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06660.rows), (2599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06661.rows), (2631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06662.rows), (2671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06663.rows), (2672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06664.rows), (2673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06665.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06665.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(2678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06666.rows), (2687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06667.rows), (2688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06668.rows), (2718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06669.rows), (2725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06670.rows), (2774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06671.rows), (2784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06672.rows), (2788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06673.rows), (2945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06674.rows), (2946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06675.rows), (2949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06676.rows), (2951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06677.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06677.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(2952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06678.rows), (2956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06679.rows), (3063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06680.rows), (3065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06681.rows), (3067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06682.rows), (3068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06683.rows), (3069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06684.rows), (3070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06685.rows), (3071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06686.rows), (3073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06687.rows), (3074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06688.rows), (3081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06689.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06689.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(3243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06690.rows), (3244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06691.rows), (3246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06692.rows), (3249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06693.rows), (3250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06694.rows), (3252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06695.rows), (3375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06696.rows), (3422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06697.rows), (3424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06698.rows), (3425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06699.rows), (3427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06700.rows), (3428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06701.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06701.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(3429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06702.rows), (3431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06703.rows), (3435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06704.rows), (3591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06705.rows), (3592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06706.rows), (3594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06707.rows), (3596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06708.rows), (3602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06709.rows), (3836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06710.rows), (3839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06711.rows), (4100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06712.rows), (4101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06713.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06713.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(4102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06714.rows), (4103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06715.rows), (4107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06716.rows), (4313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06717.rows), (4314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06718.rows), (4320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06719.rows), (4321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06720.rows), (4323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06721.rows), (4324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06722.rows), (4326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06723.rows), (5036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06724.rows), (5694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06725.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06725.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(6087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06726.rows), (6331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06727.rows), (6606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06728.rows), (6608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06729.rows), (6612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06730.rows), (6620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06731.rows), (6621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06732.rows), (6622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06733.rows), (6623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06734.rows), (6633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06735.rows), (6634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06736.rows), (6635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06737.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06737.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(6636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06738.rows), (6649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06739.rows), (6659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06740.rows), (6660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06741.rows), (6672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06742.rows), (6673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06743.rows), (6707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06744.rows), (6714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06745.rows), (6715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06746.rows), (6720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06747.rows), (6721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06748.rows), (6723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06749.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06749.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(6724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06750.rows), (6736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06751.rows), (6743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06752.rows), (6744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06753.rows), (6745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06754.rows), (6756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06755.rows), (6761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06756.rows), (6763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06757.rows), (6765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06758.rows), (6786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06759.rows), (6822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06760.rows), (6831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06761.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06761.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(6860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06762.rows), (6861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06763.rows), (6862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06764.rows), (6863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06765.rows), (6873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06766.rows), (6874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06767.rows), (6875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06768.rows), (6890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06769.rows), (6917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06770.rows), (6918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06771.rows), (6919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06772.rows), (6941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06773.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06773.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(6976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06774.rows), (7009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06775.rows), (7012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06776.rows), (7023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06777.rows), (7025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06778.rows), (7026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06779.rows), (7036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06780.rows), (7037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06781.rows), (7062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06782.rows), (7063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06783.rows), (7064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06784.rows), (7076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06785.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06785.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(7159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06786.rows), (7160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06787.rows), (7176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06788.rows), (7183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06789.rows), (7201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06790.rows), (7296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06791.rows), (7347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06792.rows), (7348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06793.rows), (7361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06794.rows), (7423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06795.rows), (7586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06796.rows), (7589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06797.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06797.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(7599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06798.rows), (7625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06799.rows), (7754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06800.rows), (7913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06801.rows), (8235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06802.rows), (8266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06803.rows), (8269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06804.rows), (8279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06805.rows), (8286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06806.rows), (8288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06807.rows), (8290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06808.rows), (8308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06809.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06809.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(8310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06810.rows), (8312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06811.rows), (8313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06812.rows), (8338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06813.rows), (8352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06814.rows), (8357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06815.rows), (8358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06816.rows), (8360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06817.rows), (8361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06818.rows), (8365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06819.rows), (8368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06820.rows), (8372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06821.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06821.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(8373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06822.rows), (8412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06823.rows), (8415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06824.rows), (8416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06825.rows), (8419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06826.rows), (8420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06827.rows), (8423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06828.rows), (8425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06829.rows), (8426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06830.rows), (8431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06831.rows), (8432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06832.rows), (8433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06833.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06833.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(8434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06834.rows), (8435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06835.rows), (8438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06836.rows), (8460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06837.rows), (8462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06838.rows), (8465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06839.rows), (8473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06840.rows), (8475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06841.rows), (8477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06842.rows), (8478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06843.rows), (8482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06844.rows), (8483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06845.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06845.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(8485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06846.rows), (8486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06847.rows), (8490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06848.rows), (8493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06849.rows), (8536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06850.rows), (8538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06851.rows), (8540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06852.rows), (8541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06853.rows), (8545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06854.rows), (8548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06855.rows), (8549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06856.rows), (8557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06857.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06857.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(8558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06858.rows), (8560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06859.rows), (8571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06860.rows), (8618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06861.rows), (8621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06862.rows), (8622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06863.rows), (8625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06864.rows), (8632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06865.rows), (8667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06866.rows), (8668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06867.rows), (8670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06868.rows), (8671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06869.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06869.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(8673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06870.rows), (8677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06871.rows), (8680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06872.rows), (8698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06873.rows), (8758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06874.rows), (8760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06875.rows), (8761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06876.rows), (8764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06877.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06877.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover06366To06878

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
