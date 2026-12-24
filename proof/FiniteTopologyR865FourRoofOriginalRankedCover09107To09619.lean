module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09107To09119
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09119To09131
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09131To09143
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09143To09155
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09155To09167
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09167To09179
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09179To09191
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09191To09203
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09203To09215
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09215To09227
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09227To09239
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09239To09251
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09251To09263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09263To09275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09275To09287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09287To09299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09299To09311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09311To09323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09323To09335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09335To09347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09347To09359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09359To09371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09371To09383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09383To09395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09395To09407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09407To09419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09419To09431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09431To09443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09443To09455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09455To09467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09467To09479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09479To09491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09491To09503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09503To09515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09515To09527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09527To09539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09539To09551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09551To09563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09563To09575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09575To09587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09587To09599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09599To09611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09611To09619

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover09107To09619

namespace Group000

def models : List (Nat × Rows) := [(16719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09107.rows), (18567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09108.rows), (596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09109.rows), (1169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09110.rows), (355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09111.rows), (471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09112.rows), (461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09113.rows), (2273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09114.rows), (1556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09115.rows), (1740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09116.rows), (725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09117.rows), (888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09118.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09118.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(1000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09119.rows), (1187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09120.rows), (1212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09121.rows), (1248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09122.rows), (1286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09123.rows), (468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09124.rows), (706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09125.rows), (736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09126.rows), (755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09127.rows), (775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09128.rows), (785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09129.rows), (792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09130.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09130.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09131.rows), (907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09132.rows), (912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09133.rows), (927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09134.rows), (937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09135.rows), (945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09136.rows), (961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09137.rows), (963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09138.rows), (968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09139.rows), (975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09140.rows), (1003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09141.rows), (1005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09142.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09142.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(1009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09143.rows), (1010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09144.rows), (1077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09145.rows), (1081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09146.rows), (1131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09147.rows), (1141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09148.rows), (1145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09149.rows), (1157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09150.rows), (1174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09151.rows), (1200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09152.rows), (1220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09153.rows), (1228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09154.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09154.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(1256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09155.rows), (1346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09156.rows), (1458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09157.rows), (1496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09158.rows), (1517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09159.rows), (1527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09160.rows), (1542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09161.rows), (1584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09162.rows), (291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09163.rows), (353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09164.rows), (418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09165.rows), (1269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09166.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09166.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(1347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09167.rows), (1373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09168.rows), (1526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09169.rows), (1550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09170.rows), (1558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09171.rows), (3127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09172.rows), (529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09173.rows), (9455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09174.rows), (1018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09175.rows), (1239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09176.rows), (1349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09177.rows), (1353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09178.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09178.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(1395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09179.rows), (1623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09180.rows), (1387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09181.rows), (460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09182.rows), (17131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09183.rows), (18964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09184.rows), (509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09185.rows), (10120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09186.rows), (10123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09187.rows), (10131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09188.rows), (10151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09189.rows), (13608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09190.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09190.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(13729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09191.rows), (14469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09192.rows), (14521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09193.rows), (14616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09194.rows), (14741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09195.rows), (15173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09196.rows), (15215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09197.rows), (15269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09198.rows), (15424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09199.rows), (15584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09200.rows), (15678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09201.rows), (15679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09202.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09202.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(15764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09203.rows), (15821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09204.rows), (16171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09205.rows), (16607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09206.rows), (16612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09207.rows), (17038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09208.rows), (6021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09209.rows), (6075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09210.rows), (6241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09211.rows), (6310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09212.rows), (7815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09213.rows), (4583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09214.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09214.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(5329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09215.rows), (7810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09216.rows), (6005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09217.rows), (7631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09218.rows), (575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09219.rows), (631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09220.rows), (683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09221.rows), (101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09222.rows), (323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09223.rows), (331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09224.rows), (332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09225.rows), (1591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09226.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09226.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(1645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09227.rows), (3693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09228.rows), (2286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09229.rows), (2322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09230.rows), (2372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09231.rows), (114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09232.rows), (186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09233.rows), (250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09234.rows), (338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09235.rows), (1478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09236.rows), (3710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09237.rows), (2114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09238.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09238.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(2259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09239.rows), (2285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09240.rows), (2329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09241.rows), (11652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09242.rows), (11660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09243.rows), (11691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09244.rows), (11777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09245.rows), (1238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09246.rows), (2427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09247.rows), (2934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09248.rows), (3043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09249.rows), (125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09250.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09251.rows), (4792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09252.rows), (4984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09253.rows), (5001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09254.rows), (5003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09255.rows), (5006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09256.rows), (5116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09257.rows), (5125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09258.rows), (5131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09259.rows), (5142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09260.rows), (5146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09261.rows), (5265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09262.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(5356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09263.rows), (5360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09264.rows), (5586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09265.rows), (5592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09266.rows), (5596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09267.rows), (5609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09268.rows), (5796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09269.rows), (5802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09270.rows), (5818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09271.rows), (5921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09272.rows), (5925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09273.rows), (7893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09274.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(7897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09275.rows), (10815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09276.rows), (10818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09277.rows), (11529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09278.rows), (11686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09279.rows), (11688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09280.rows), (11836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09281.rows), (2420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09282.rows), (4817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09283.rows), (5107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09284.rows), (7908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09285.rows), (8000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09286.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(8001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09287.rows), (11544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09288.rows), (1874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09289.rows), (7912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09290.rows), (11847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09291.rows), (15468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09292.rows), (16528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09293.rows), (16716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09294.rows), (16981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09295.rows), (17085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09296.rows), (1647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09297.rows), (7231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09298.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(7453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09299.rows), (7317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09300.rows), (7383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09301.rows), (7647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09302.rows), (7784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09303.rows), (7804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09304.rows), (7935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09305.rows), (12494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09306.rows), (7621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09307.rows), (12373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09308.rows), (12618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09309.rows), (11664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09310.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(18932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09311.rows), (17828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09312.rows), (6585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09313.rows), (6538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09314.rows), (11953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09315.rows), (18969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09316.rows), (17129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09317.rows), (5476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09318.rows), (5848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09319.rows), (5866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09320.rows), (5516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09321.rows), (666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09322.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09323.rows), (892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09324.rows), (1163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09325.rows), (660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09326.rows), (763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09327.rows), (1076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09328.rows), (1109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09329.rows), (1235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09330.rows), (1672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09331.rows), (1680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09332.rows), (440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09333.rows), (470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09334.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(1291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09335.rows), (457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09336.rows), (1094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09337.rows), (1667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09338.rows), (1273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09339.rows), (1559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09340.rows), (8095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09341.rows), (8096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09342.rows), (8099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09343.rows), (8813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09344.rows), (8814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09345.rows), (8817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09346.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(13066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09347.rows), (13067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09348.rows), (14074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09349.rows), (15291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09350.rows), (15352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09351.rows), (15356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09352.rows), (15360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09353.rows), (15377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09354.rows), (15394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09355.rows), (15415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09356.rows), (15511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09357.rows), (15539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09358.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(15565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09359.rows), (16203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09360.rows), (16276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09361.rows), (16286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09362.rows), (16295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09363.rows), (16328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09364.rows), (16329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09365.rows), (16504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09366.rows), (16602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09367.rows), (16798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09368.rows), (16819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09369.rows), (16836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09370.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(16844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09371.rows), (16848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09372.rows), (16855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09373.rows), (17612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09374.rows), (17779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09375.rows), (18248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09376.rows), (18745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09377.rows), (671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09378.rows), (729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09379.rows), (731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09380.rows), (759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09381.rows), (823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09382.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09383.rows), (1493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09384.rows), (1515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09385.rows), (1522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09386.rows), (1648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09387.rows), (430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09388.rows), (442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09389.rows), (1592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09390.rows), (1594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09391.rows), (1350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09392.rows), (7437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09393.rows), (18903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09394.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(7768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09395.rows), (12512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09396.rows), (12429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09397.rows), (18939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09398.rows), (244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09399.rows), (11658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09400.rows), (16011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09401.rows), (4821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09402.rows), (11735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09403.rows), (2852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09404.rows), (2331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09405.rows), (290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09406.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(18963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09407.rows), (4916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09408.rows), (5830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09409.rows), (5335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09410.rows), (15233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09411.rows), (15547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09412.rows), (16454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09413.rows), (16511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09414.rows), (16717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09415.rows), (16829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09416.rows), (18972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09417.rows), (123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09418.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09419.rows), (709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09420.rows), (1170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09421.rows), (1121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09422.rows), (1318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09423.rows), (1438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09424.rows), (17910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09425.rows), (5980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09426.rows), (5676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09427.rows), (5861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09428.rows), (5748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09429.rows), (6057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09430.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(16403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09431.rows), (712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09432.rows), (1083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09433.rows), (1146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09434.rows), (531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09435.rows), (536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09436.rows), (719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09437.rows), (788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09438.rows), (852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09439.rows), (1044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09440.rows), (1047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09441.rows), (1136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09442.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(1253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09443.rows), (1360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09444.rows), (1473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09445.rows), (325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09446.rows), (429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09447.rows), (450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09448.rows), (1019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09449.rows), (1242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09450.rows), (1243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09451.rows), (1324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09452.rows), (1327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09453.rows), (1330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09454.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(1449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09455.rows), (1575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09456.rows), (2921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09457.rows), (4423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09458.rows), (1975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09459.rows), (2013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09460.rows), (602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09461.rows), (11662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09462.rows), (11786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09463.rows), (11796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09464.rows), (11813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09465.rows), (4289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09466.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(5597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09467.rows), (5815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09468.rows), (6033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09469.rows), (11669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09470.rows), (11842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09471.rows), (5126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09472.rows), (11840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09473.rows), (5460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09474.rows), (724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09475.rows), (846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09476.rows), (589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09477.rows), (1345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09478.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(1610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09479.rows), (10078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09480.rows), (10082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09481.rows), (14466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09482.rows), (14519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09483.rows), (15171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09484.rows), (15507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09485.rows), (16603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09486.rows), (17086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09487.rows), (1184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09488.rows), (1064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09489.rows), (383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09490.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09491.rows), (2138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09492.rows), (2177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09493.rows), (100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09494.rows), (384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09495.rows), (513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09496.rows), (2889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09497.rows), (2903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09498.rows), (3523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09499.rows), (4197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09500.rows), (2017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09501.rows), (2246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09502.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(5071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09503.rows), (5721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09504.rows), (5999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09505.rows), (6015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09506.rows), (7173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09507.rows), (7215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09508.rows), (9161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09509.rows), (11534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09510.rows), (2429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09511.rows), (5272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09512.rows), (5881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09513.rows), (6072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09514.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(6931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09515.rows), (6936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09516.rows), (18904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09517.rows), (18971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09518.rows), (2087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09519.rows), (107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09520.rows), (239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09521.rows), (2066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09522.rows), (2264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09523.rows), (2368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09524.rows), (122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09525.rows), (226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09526.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(2280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09527.rows), (2356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09528.rows), (6269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09529.rows), (28, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09530.rows), (4735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09531.rows), (4741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09532.rows), (4794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09533.rows), (4815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09534.rows), (5923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09535.rows), (5948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09536.rows), (6040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09537.rows), (2386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09538.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(2387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09539.rows), (5732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09540.rows), (5805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09541.rows), (6037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09542.rows), (6791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09543.rows), (12183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09544.rows), (12491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09545.rows), (5332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09546.rows), (6041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09547.rows), (6843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09548.rows), (6895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09549.rows), (12086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09550.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(12370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09551.rows), (12416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09552.rows), (14956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09553.rows), (16975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09554.rows), (17041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09555.rows), (18877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09556.rows), (1416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09557.rows), (38, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09558.rows), (2251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09559.rows), (354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09560.rows), (952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09561.rows), (2332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09562.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(1600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09563.rows), (2330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09564.rows), (5362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09565.rows), (572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09566.rows), (624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09567.rows), (2361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09568.rows), (400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09569.rows), (10039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09570.rows), (4133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09571.rows), (3394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09572.rows), (1226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09573.rows), (2306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09574.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(2369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09575.rows), (2371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09576.rows), (3893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09577.rows), (7991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09578.rows), (560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09579.rows), (851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09580.rows), (1071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09581.rows), (1178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09582.rows), (1188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09583.rows), (593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09584.rows), (595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09585.rows), (984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09586.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(1322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09587.rows), (1351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09588.rows), (1410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09589.rows), (1457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09590.rows), (1508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09591.rows), (466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09592.rows), (1118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09593.rows), (1361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09594.rows), (1385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09595.rows), (1404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09596.rows), (1405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09597.rows), (1460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09598.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09599.rows), (993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09600.rows), (498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09601.rows), (493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09602.rows), (18901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09603.rows), (15224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09604.rows), (15508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09605.rows), (15534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09606.rows), (15536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09607.rows), (15537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09608.rows), (15542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09609.rows), (15581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09610.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(15634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09611.rows), (16160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09612.rows), (16450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09613.rows), (16501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09614.rows), (16502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09615.rows), (16600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09616.rows), (16666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09617.rows), (16713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09618.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09618.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover09107To09619

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
