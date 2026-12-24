module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08414To08426
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08426To08438
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08438To08450
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08450To08462
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08462To08474
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08474To08486
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08486To08498
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08498To08510
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08510To08522
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08522To08534
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08534To08546
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08546To08558
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08558To08570
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08570To08582
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08582To08594
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08594To08606
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08606To08618
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08618To08630
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08630To08642
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08642To08654
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08654To08666
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08666To08678
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08678To08686

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover08414To08686

namespace Group000

def models : List (Nat × Rows) := [(9224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08414.rows), (9236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08415.rows), (9312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08416.rows), (9475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08417.rows), (9476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08418.rows), (9478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08419.rows), (9571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08420.rows), (9572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08421.rows), (9674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08422.rows), (9718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08423.rows), (9827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08424.rows), (9944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08425.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08425.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(9945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08426.rows), (9947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08427.rows), (9948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08428.rows), (10212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08429.rows), (10238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08430.rows), (10263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08431.rows), (10270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08432.rows), (10292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08433.rows), (11069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08434.rows), (11236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08435.rows), (12672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08436.rows), (12934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08437.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08437.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(13156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08438.rows), (13375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08439.rows), (13376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08440.rows), (13420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08441.rows), (13601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08442.rows), (13770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08443.rows), (14116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08444.rows), (14117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08445.rows), (14125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08446.rows), (14179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08447.rows), (14211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08448.rows), (14512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08449.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08449.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(14546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08450.rows), (14549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08451.rows), (14551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08452.rows), (14568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08453.rows), (14576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08454.rows), (14656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08455.rows), (14660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08456.rows), (14661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08457.rows), (14665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08458.rows), (14731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08459.rows), (14878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08460.rows), (14954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08461.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08461.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(14960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08462.rows), (14965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08463.rows), (14987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08464.rows), (14995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08465.rows), (15002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08466.rows), (15014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08467.rows), (15021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08468.rows), (15054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08469.rows), (15136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08470.rows), (15379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08471.rows), (15693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08472.rows), (15694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08473.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08473.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(15715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08474.rows), (15754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08475.rows), (15836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08476.rows), (15924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08477.rows), (15925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08478.rows), (16009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08479.rows), (16015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08480.rows), (16022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08481.rows), (16028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08482.rows), (16039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08483.rows), (16044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08484.rows), (16054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08485.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08485.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(16063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08486.rows), (16119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08487.rows), (16120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08488.rows), (16557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08489.rows), (16617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08490.rows), (16639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08491.rows), (17103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08492.rows), (17106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08493.rows), (17469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08494.rows), (17697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08495.rows), (18499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08496.rows), (18500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08497.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08497.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(18822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08498.rows), (18824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08499.rows), (18828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08500.rows), (18829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08501.rows), (18833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08502.rows), (18836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08503.rows), (18843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08504.rows), (18844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08505.rows), (18850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08506.rows), (18851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08507.rows), (1162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08508.rows), (1191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08509.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08509.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(1218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08510.rows), (1514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08511.rows), (1380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08512.rows), (1506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08513.rows), (1521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08514.rows), (1104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08515.rows), (17781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08516.rows), (18514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08517.rows), (18920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08518.rows), (18938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08519.rows), (10064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08520.rows), (2421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08521.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08521.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(2471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08522.rows), (1129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08523.rows), (805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08524.rows), (1035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08525.rows), (1134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08526.rows), (294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08527.rows), (309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08528.rows), (1376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08529.rows), (1548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08530.rows), (609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08531.rows), (18512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08532.rows), (18919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08533.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08533.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(16885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08534.rows), (18967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08535.rows), (8888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08536.rows), (9067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08537.rows), (9129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08538.rows), (9195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08539.rows), (10260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08540.rows), (10314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08541.rows), (13633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08542.rows), (14573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08543.rows), (14585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08544.rows), (14699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08545.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08545.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(15163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08546.rows), (16260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08547.rows), (16556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08548.rows), (16659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08549.rows), (16939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08550.rows), (16997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08551.rows), (17511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08552.rows), (18569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08553.rows), (18853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08554.rows), (18883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08555.rows), (18900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08556.rows), (830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08557.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08557.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08558.rows), (948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08559.rows), (1144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08560.rows), (1257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08561.rows), (443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08562.rows), (956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08563.rows), (1038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08564.rows), (1087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08565.rows), (1108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08566.rows), (1206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08567.rows), (1544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08568.rows), (1595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08569.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08569.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(1677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08570.rows), (171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08571.rows), (267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08572.rows), (386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08573.rows), (1388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08574.rows), (1391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08575.rows), (1491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08576.rows), (507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08577.rows), (737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08578.rows), (854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08579.rows), (862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08580.rows), (897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08581.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08581.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08582.rows), (1411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08583.rows), (2381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08584.rows), (2383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08585.rows), (512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08586.rows), (16862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08587.rows), (18473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08588.rows), (2479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08589.rows), (18897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08590.rows), (884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08591.rows), (901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08592.rows), (1608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08593.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08593.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(1611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08594.rows), (1702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08595.rows), (1625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08596.rows), (1705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08597.rows), (1712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08598.rows), (8960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08599.rows), (10200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08600.rows), (10334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08601.rows), (10858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08602.rows), (10953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08603.rows), (13080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08604.rows), (13125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08605.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08605.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(14507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08606.rows), (14514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08607.rows), (14533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08608.rows), (14631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08609.rows), (14692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08610.rows), (14879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08611.rows), (14940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08612.rows), (15042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08613.rows), (15354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08614.rows), (15689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08615.rows), (15699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08616.rows), (15998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08617.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08617.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(15999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08618.rows), (16038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08619.rows), (16041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08620.rows), (16043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08621.rows), (16049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08622.rows), (16113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08623.rows), (16115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08624.rows), (16298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08625.rows), (16550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08626.rows), (16662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08627.rows), (17138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08628.rows), (18346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08629.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08629.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(18422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08630.rows), (18430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08631.rows), (18676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08632.rows), (18678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08633.rows), (18685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08634.rows), (18961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08635.rows), (1181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08636.rows), (1233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08637.rows), (1274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08638.rows), (659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08639.rows), (756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08640.rows), (941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08641.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08641.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08642.rows), (1095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08643.rows), (1100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08644.rows), (1177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08645.rows), (1263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08646.rows), (1271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08647.rows), (1446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08648.rows), (791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08649.rows), (910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08650.rows), (1375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08651.rows), (1560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08652.rows), (1689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08653.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08653.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(1717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08654.rows), (2447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08655.rows), (2440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08656.rows), (1186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08657.rows), (1578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08658.rows), (1583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08659.rows), (646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08660.rows), (9934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08661.rows), (10040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08662.rows), (8573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08663.rows), (8662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08664.rows), (8700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08665.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08665.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(9823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08666.rows), (9942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08667.rows), (18857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08668.rows), (18918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08669.rows), (8809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08670.rows), (9935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08671.rows), (9943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08672.rows), (18885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08673.rows), (8810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08674.rows), (13065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08675.rows), (14051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08676.rows), (10073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08677.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08677.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(16861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08678.rows), (16922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08679.rows), (17005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08680.rows), (17019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08681.rows), (17024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08682.rows), (10041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08683.rows), (8962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08684.rows), (13114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08685.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08685.first_cover

end Group022

def models : List (Nat × Rows) := ((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ (Group006.models ++ Group007.models)) ++ (Group008.models ++ (Group009.models ++ Group010.models)))) ++ (((Group011.models ++ (Group012.models ++ Group013.models)) ++ (Group014.models ++ (Group015.models ++ Group016.models))) ++ ((Group017.models ++ (Group018.models ++ Group019.models)) ++ (Group020.models ++ (Group021.models ++ Group022.models)))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions (DispositionBank.append Group006.dispositions Group007.dispositions)) (DispositionBank.append Group008.dispositions (DispositionBank.append Group009.dispositions Group010.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group011.dispositions (DispositionBank.append Group012.dispositions Group013.dispositions)) (DispositionBank.append Group014.dispositions (DispositionBank.append Group015.dispositions Group016.dispositions))) (DispositionBank.append (DispositionBank.append Group017.dispositions (DispositionBank.append Group018.dispositions Group019.dispositions)) (DispositionBank.append Group020.dispositions (DispositionBank.append Group021.dispositions Group022.dispositions)))))

theorem count : models.length = 272 := rfl

#print axioms complete
#print axioms count
end RankedCover08414To08686

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
