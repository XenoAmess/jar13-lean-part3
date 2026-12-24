module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02321To02333
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02333To02345
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02345To02357
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02357To02369
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02369To02381
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02381To02393
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02393To02405
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02405To02417
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02417To02429
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02429To02441
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02441To02453
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02453To02465
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02465To02477
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02477To02487

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover02321To02487

namespace Group000

def models : List (Nat × Rows) := [(549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02321.rows), (550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02322.rows), (563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02323.rows), (573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02324.rows), (580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02325.rows), (581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02326.rows), (583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02327.rows), (584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02328.rows), (586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02329.rows), (597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02330.rows), (605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02331.rows), (616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02332.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02332.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02333.rows), (632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02334.rows), (634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02335.rows), (635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02336.rows), (637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02337.rows), (638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02338.rows), (649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02339.rows), (655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02340.rows), (656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02341.rows), (669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02342.rows), (681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02343.rows), (687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02344.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02344.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02345.rows), (693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02346.rows), (695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02347.rows), (696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02348.rows), (697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02349.rows), (699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02350.rows), (713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02351.rows), (717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02352.rows), (732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02353.rows), (738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02354.rows), (750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02355.rows), (753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02356.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02356.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02357.rows), (762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02358.rows), (768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02359.rows), (780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02360.rows), (796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02361.rows), (806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02362.rows), (813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02363.rows), (814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02364.rows), (816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02365.rows), (817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02366.rows), (819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02367.rows), (832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02368.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02368.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02369.rows), (837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02370.rows), (864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02371.rows), (874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02372.rows), (878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02373.rows), (880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02374.rows), (906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02375.rows), (924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02376.rows), (949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02377.rows), (957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02378.rows), (959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02379.rows), (967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02380.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02380.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02381.rows), (992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02382.rows), (1016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02383.rows), (1026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02384.rows), (1028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02385.rows), (1045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02386.rows), (1053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02387.rows), (1057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02388.rows), (1058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02389.rows), (1059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02390.rows), (1084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02391.rows), (1090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02392.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02392.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(1122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02393.rows), (1126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02394.rows), (1148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02395.rows), (1154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02396.rows), (1156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02397.rows), (1173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02398.rows), (1194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02399.rows), (1199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02400.rows), (1276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02401.rows), (1278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02402.rows), (1296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02403.rows), (1306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02404.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02404.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(1323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02405.rows), (1325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02406.rows), (1333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02407.rows), (1337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02408.rows), (1338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02409.rows), (1339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02410.rows), (1364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02411.rows), (1370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02412.rows), (1398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02413.rows), (1413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02414.rows), (1421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02415.rows), (1425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02416.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02416.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(1426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02417.rows), (1427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02418.rows), (1439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02419.rows), (1468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02420.rows), (1471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02421.rows), (1476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02422.rows), (1483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02423.rows), (1485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02424.rows), (1486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02425.rows), (1490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02426.rows), (1503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02427.rows), (1512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02428.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02428.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(1519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02429.rows), (1536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02430.rows), (1564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02431.rows), (1585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02432.rows), (1587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02433.rows), (1597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02434.rows), (1603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02435.rows), (1605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02436.rows), (1609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02437.rows), (1618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02438.rows), (1629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02439.rows), (1664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02440.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02440.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(1694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02441.rows), (1703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02442.rows), (2194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02443.rows), (2293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02444.rows), (2328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02445.rows), (5531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02446.rows), (2601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02447.rows), (4335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02448.rows), (4828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02449.rows), (4830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02450.rows), (6717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02451.rows), (6767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02452.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02452.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(6818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02453.rows), (7018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02454.rows), (7148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02455.rows), (7573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02456.rows), (7820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02457.rows), (8437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02458.rows), (8550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02459.rows), (9292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02460.rows), (9447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02461.rows), (9924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02462.rows), (10603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02463.rows), (10692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02464.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02464.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(11022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02465.rows), (11138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02466.rows), (11339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02467.rows), (11425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02468.rows), (12140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02469.rows), (12757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02470.rows), (12863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02471.rows), (13684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02472.rows), (13696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02473.rows), (13816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02474.rows), (13839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02475.rows), (13856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02476.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02476.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(13879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02477.rows), (13982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02478.rows), (13987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02479.rows), (13997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02480.rows), (14037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02481.rows), (14101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02482.rows), (14393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02483.rows), (14562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02484.rows), (17279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02485.rows), (17863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02486.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02486.first_cover

end Group013

def models : List (Nat × Rows) := (((Group000.models ++ (Group001.models ++ Group002.models)) ++ ((Group003.models ++ Group004.models) ++ (Group005.models ++ Group006.models))) ++ ((Group007.models ++ (Group008.models ++ Group009.models)) ++ ((Group010.models ++ Group011.models) ++ (Group012.models ++ Group013.models))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions (DispositionBank.append Group001.dispositions Group002.dispositions)) (DispositionBank.append (DispositionBank.append Group003.dispositions Group004.dispositions) (DispositionBank.append Group005.dispositions Group006.dispositions))) (DispositionBank.append (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)) (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions Group013.dispositions))))

theorem count : models.length = 166 := rfl

#print axioms complete
#print axioms count
end RankedCover02321To02487

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
