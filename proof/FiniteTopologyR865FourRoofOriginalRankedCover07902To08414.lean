module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07902To07914
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07914To07926
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07926To07938
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07938To07950
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07950To07962
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07962To07974
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07974To07986
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07986To07998
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07998To08010
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08010To08022
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08022To08034
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08034To08046
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08046To08058
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08058To08070
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08070To08082
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08082To08094
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08094To08106
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08106To08118
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08118To08130
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08130To08142
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08142To08154
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08154To08166
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08166To08178
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08178To08190
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08190To08202
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08202To08214
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08214To08226
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08226To08238
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08238To08250
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08250To08262
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08262To08274
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08274To08286
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08286To08298
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08298To08310
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08310To08322
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08322To08334
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08334To08346
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08346To08358
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08358To08370
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08370To08382
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08382To08394
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08394To08406
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08406To08414

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover07902To08414

namespace Group000

def models : List (Nat × Rows) := [(18152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07902.rows), (18263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07903.rows), (18276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07904.rows), (18724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07905.rows), (18862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07906.rows), (18911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07907.rows), (711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07908.rows), (1043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07909.rows), (1250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07910.rows), (1111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07911.rows), (1499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07912.rows), (1673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07913.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07913.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(2323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07914.rows), (938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07915.rows), (1450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07916.rows), (1641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07917.rows), (1688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07918.rows), (2375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07919.rows), (1314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07920.rows), (18895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07921.rows), (9227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07922.rows), (15760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07923.rows), (17709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07924.rows), (2487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07925.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07925.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(2490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07926.rows), (2491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07927.rows), (2493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07928.rows), (2495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07929.rows), (2498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07930.rows), (2501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07931.rows), (2506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07932.rows), (8260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07933.rows), (8504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07934.rows), (8906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07935.rows), (8911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07936.rows), (8917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07937.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07937.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(8943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07938.rows), (8984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07939.rows), (9002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07940.rows), (9068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07941.rows), (9073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07942.rows), (9082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07943.rows), (9108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07944.rows), (9109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07945.rows), (9169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07946.rows), (9176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07947.rows), (9201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07948.rows), (9203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07949.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07949.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(9241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07950.rows), (9265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07951.rows), (9294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07952.rows), (9299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07953.rows), (9339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07954.rows), (9363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07955.rows), (9364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07956.rows), (9366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07957.rows), (9484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07958.rows), (9485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07959.rows), (9486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07960.rows), (9490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07961.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07961.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(9491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07962.rows), (9496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07963.rows), (9579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07964.rows), (9580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07965.rows), (9585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07966.rows), (9588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07967.rows), (9678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07968.rows), (9727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07969.rows), (9733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07970.rows), (9835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07971.rows), (9953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07972.rows), (9955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07973.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07973.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(9960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07974.rows), (10215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07975.rows), (10227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07976.rows), (10289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07977.rows), (10333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07978.rows), (10359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07979.rows), (10362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07980.rows), (10443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07981.rows), (10501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07982.rows), (10556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07983.rows), (10571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07984.rows), (10958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07985.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07985.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(10961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07986.rows), (11014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07987.rows), (11242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07988.rows), (11356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07989.rows), (11389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07990.rows), (12702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07991.rows), (13111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07992.rows), (13213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07993.rows), (13260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07994.rows), (13342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07995.rows), (13360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07996.rows), (13362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07997.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07997.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(13381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07998.rows), (13396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07999.rows), (13397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08000.rows), (13447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08001.rows), (13549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08002.rows), (13557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08003.rows), (14052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08004.rows), (14180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08005.rows), (14232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08006.rows), (14517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08007.rows), (14662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08008.rows), (14669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08009.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08009.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(14680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08010.rows), (14753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08011.rows), (14833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08012.rows), (14881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08013.rows), (14882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08014.rows), (14950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08015.rows), (14958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08016.rows), (14962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08017.rows), (14968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08018.rows), (14977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08019.rows), (14997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08020.rows), (15004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08021.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08021.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(15009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08022.rows), (15017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08023.rows), (15057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08024.rows), (15144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08025.rows), (15148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08026.rows), (15695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08027.rows), (15696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08028.rows), (15726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08029.rows), (16012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08030.rows), (16309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08031.rows), (16320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08032.rows), (16321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08033.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08033.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(16324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08034.rows), (16326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08035.rows), (16327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08036.rows), (16338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08037.rows), (16340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08038.rows), (16342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08039.rows), (16343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08040.rows), (16344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08041.rows), (16346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08042.rows), (16356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08043.rows), (16357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08044.rows), (16358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08045.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08045.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(16365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08046.rows), (16366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08047.rows), (16367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08048.rows), (16369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08049.rows), (16372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08050.rows), (16387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08051.rows), (16389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08052.rows), (16391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08053.rows), (16404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08054.rows), (16405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08055.rows), (16407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08056.rows), (16409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08057.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08057.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(16410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08058.rows), (16412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08059.rows), (16413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08060.rows), (16558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08061.rows), (16779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08062.rows), (17197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08063.rows), (17558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08064.rows), (18255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08065.rows), (18257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08066.rows), (18262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08067.rows), (18264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08068.rows), (18267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08069.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08069.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(18269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08070.rows), (18274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08071.rows), (18281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08072.rows), (18283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08073.rows), (18290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08074.rows), (18299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08075.rows), (18307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08076.rows), (18308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08077.rows), (18605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08078.rows), (18608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08079.rows), (18681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08080.rows), (18683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08081.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08081.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(18688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08082.rows), (18690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08083.rows), (18693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08084.rows), (18700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08085.rows), (18707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08086.rows), (18722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08087.rows), (18723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08088.rows), (18733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08089.rows), (930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08090.rows), (774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08091.rows), (1195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08092.rows), (1231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08093.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08093.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(1267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08094.rows), (1489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08095.rows), (1516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08096.rows), (1646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08097.rows), (936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08098.rows), (1561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08099.rows), (1554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08100.rows), (5624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08101.rows), (5934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08102.rows), (4201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08103.rows), (5814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08104.rows), (5728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08105.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08105.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(1065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08106.rows), (1070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08107.rows), (1096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08108.rows), (1293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08109.rows), (1674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08110.rows), (1701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08111.rows), (1718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08112.rows), (1696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08113.rows), (990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08114.rows), (1289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08115.rows), (18517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08116.rows), (8660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08117.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08117.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(16943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08118.rows), (18921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08119.rows), (9933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08120.rows), (10140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08121.rows), (10143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08122.rows), (10148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08123.rows), (10171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08124.rows), (15512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08125.rows), (16433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08126.rows), (16439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08127.rows), (16863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08128.rows), (16902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08129.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08129.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(16910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08130.rows), (16924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08131.rows), (17021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08132.rows), (17022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08133.rows), (17025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08134.rows), (17033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08135.rows), (18360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08136.rows), (18876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08137.rows), (1247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08138.rows), (1063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08139.rows), (1488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08140.rows), (1505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08141.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08141.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(1343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08142.rows), (5823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08143.rows), (7712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08144.rows), (7726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08145.rows), (8912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08146.rows), (8913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08147.rows), (8942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08148.rows), (8986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08149.rows), (9083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08150.rows), (9164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08151.rows), (9174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08152.rows), (9202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08153.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08153.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(9272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08154.rows), (9277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08155.rows), (9316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08156.rows), (9956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08157.rows), (10346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08158.rows), (10866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08159.rows), (11075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08160.rows), (11077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08161.rows), (11244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08162.rows), (12009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08163.rows), (12639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08164.rows), (12811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08165.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08165.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(13106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08166.rows), (13146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08167.rows), (13337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08168.rows), (14158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08169.rows), (14667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08170.rows), (14978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08171.rows), (14980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08172.rows), (16005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08173.rows), (16289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08174.rows), (18268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08175.rows), (18275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08176.rows), (18282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08177.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08177.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(17728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08178.rows), (10141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08179.rows), (1192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08180.rows), (252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08181.rows), (590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08182.rows), (618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08183.rows), (665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08184.rows), (722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08185.rows), (740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08186.rows), (776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08187.rows), (859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08188.rows), (904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08189.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08189.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(1202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08190.rows), (1258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08191.rows), (1447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08192.rows), (1452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08193.rows), (1579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08194.rows), (1616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08195.rows), (1639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08196.rows), (1678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08197.rows), (109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08198.rows), (319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08199.rows), (391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08200.rows), (1356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08201.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08201.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(1379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08202.rows), (1433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08203.rows), (1448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08204.rows), (1453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08205.rows), (1494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08206.rows), (1520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08207.rows), (1547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08208.rows), (1566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08209.rows), (1613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08210.rows), (1637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08211.rows), (17034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08212.rows), (18952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08213.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08213.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08214.rows), (11808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08215.rows), (260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08216.rows), (478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08217.rows), (504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08218.rows), (377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08219.rows), (4814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08220.rows), (11530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08221.rows), (11788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08222.rows), (11807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08223.rows), (11825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08224.rows), (11828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08225.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08225.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(17027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08226.rows), (17043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08227.rows), (2936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08228.rows), (14535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08229.rows), (18383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08230.rows), (15178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08231.rows), (4813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08232.rows), (7910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08233.rows), (11547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08234.rows), (6317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08235.rows), (6318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08236.rows), (6320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08237.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08237.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(6369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08238.rows), (6370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08239.rows), (6449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08240.rows), (8115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08241.rows), (8318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08242.rows), (8377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08243.rows), (8380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08244.rows), (8721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08245.rows), (9104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08246.rows), (9175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08247.rows), (9196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08248.rows), (9946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08249.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08249.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(10044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08250.rows), (10098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08251.rows), (10211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08252.rows), (10218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08253.rows), (10265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08254.rows), (10294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08255.rows), (10551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08256.rows), (12697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08257.rows), (12771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08258.rows), (13101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08259.rows), (13336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08260.rows), (13539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08261.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08261.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(13723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08262.rows), (14053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08263.rows), (14057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08264.rows), (14120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08265.rows), (14124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08266.rows), (14128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08267.rows), (14129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08268.rows), (14130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08269.rows), (14140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08270.rows), (14141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08271.rows), (14144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08272.rows), (14146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08273.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08273.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(14153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08274.rows), (14154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08275.rows), (14167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08276.rows), (14182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08277.rows), (14183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08278.rows), (14187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08279.rows), (14191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08280.rows), (14213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08281.rows), (14283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08282.rows), (14506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08283.rows), (14509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08284.rows), (14511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08285.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08285.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(14515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08286.rows), (14657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08287.rows), (14829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08288.rows), (14883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08289.rows), (14945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08290.rows), (14993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08291.rows), (15061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08292.rows), (15210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08293.rows), (15236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08294.rows), (15718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08295.rows), (15722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08296.rows), (16003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08297.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08297.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(16004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08298.rows), (16051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08299.rows), (16428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08300.rows), (16869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08301.rows), (16888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08302.rows), (16988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08303.rows), (17029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08304.rows), (17030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08305.rows), (17047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08306.rows), (17048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08307.rows), (17142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08308.rows), (17152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08309.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08309.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(17207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08310.rows), (17763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08311.rows), (17774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08312.rows), (18124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08313.rows), (18340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08314.rows), (18774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08315.rows), (18946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08316.rows), (18858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08317.rows), (18872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08318.rows), (17775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08319.rows), (988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08320.rows), (1268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08321.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08321.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(1557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08322.rows), (1571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08323.rows), (8034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08324.rows), (8053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08325.rows), (8142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08326.rows), (8378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08327.rows), (8503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08328.rows), (8723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08329.rows), (10261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08330.rows), (11313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08331.rows), (11383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08332.rows), (13906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08333.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08333.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(14121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08334.rows), (14138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08335.rows), (14237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08336.rows), (14990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08337.rows), (15066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08338.rows), (15069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08339.rows), (15143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08340.rows), (16025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08341.rows), (16046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08342.rows), (16124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08343.rows), (17665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08344.rows), (18431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08345.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08345.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(18852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08346.rows), (1631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08347.rows), (1607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08348.rows), (1711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08349.rows), (1624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08350.rows), (1576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08351.rows), (16875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08352.rows), (18906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08353.rows), (16261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08354.rows), (10061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08355.rows), (10062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08356.rows), (10067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08357.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08357.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(10075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08358.rows), (15518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08359.rows), (16425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08360.rows), (16880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08361.rows), (18459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08362.rows), (1222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08363.rows), (500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08364.rows), (10331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08365.rows), (8038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08366.rows), (8046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08367.rows), (8112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08368.rows), (8141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08369.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08369.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(8202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08370.rows), (8204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08371.rows), (8243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08372.rows), (8246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08373.rows), (8316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08374.rows), (8317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08375.rows), (8319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08376.rows), (8320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08377.rows), (8375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08378.rows), (8376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08379.rows), (8442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08380.rows), (8501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08381.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08381.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(8502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08382.rows), (8505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08383.rows), (8578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08384.rows), (8719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08385.rows), (8720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08386.rows), (8722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08387.rows), (8878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08388.rows), (8879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08389.rows), (8887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08390.rows), (8889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08391.rows), (8907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08392.rows), (8908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08393.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08393.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(8909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08394.rows), (8914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08395.rows), (8967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08396.rows), (8968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08397.rows), (8969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08398.rows), (8973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08399.rows), (9017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08400.rows), (9066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08401.rows), (9069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08402.rows), (9070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08403.rows), (9071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08404.rows), (9076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08405.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08405.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(9084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08406.rows), (9087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08407.rows), (9102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08408.rows), (9103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08409.rows), (9105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08410.rows), (9128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08411.rows), (9130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08412.rows), (9194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08413.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08413.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover07902To08414

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
