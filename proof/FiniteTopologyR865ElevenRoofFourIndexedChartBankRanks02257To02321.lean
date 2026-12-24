module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02253To02265
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02265To02277
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02277To02289
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02289To02301
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02301To02313
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02313To02321

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02257To02321

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block02257To02265

def models : List (Nat × Rows) := [(140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02257.rows), (141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02258.rows), (142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02259.rows), (144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02260.rows), (163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02261.rows), (164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02262.rows), (169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02263.rows), (179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02264.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02264.first_cover

end Block02257To02265

namespace Block02265To02273

def models : List (Nat × Rows) := [(181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02265.rows), (182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02266.rows), (187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02267.rows), (189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02268.rows), (190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02269.rows), (194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02270.rows), (259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02271.rows), (269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02272.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02272.first_cover

end Block02265To02273

namespace Block02273To02281

def models : List (Nat × Rows) := [(271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02273.rows), (272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02274.rows), (277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02275.rows), (279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02276.rows), (280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02277.rows), (284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02278.rows), (293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02279.rows), (295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02280.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02280.first_cover

end Block02273To02281

namespace Block02281To02289

def models : List (Nat × Rows) := [(298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02281.rows), (302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02282.rows), (303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02283.rows), (304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02284.rows), (310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02285.rows), (318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02286.rows), (327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02287.rows), (334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02288.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02288.first_cover

end Block02281To02289

namespace Block02289To02297

def models : List (Nat × Rows) := [(337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02289.rows), (339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02290.rows), (341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02291.rows), (345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02292.rows), (346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02293.rows), (348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02294.rows), (356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02295.rows), (361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02296.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02296.first_cover

end Block02289To02297

namespace Block02297To02305

def models : List (Nat × Rows) := [(399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02297.rows), (405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02298.rows), (408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02299.rows), (410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02300.rows), (413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02301.rows), (421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02302.rows), (426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02303.rows), (428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02304.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02304.first_cover

end Block02297To02305

namespace Block02305To02313

def models : List (Nat × Rows) := [(444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02305.rows), (451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02306.rows), (462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02307.rows), (465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02308.rows), (495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02309.rows), (497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02310.rows), (516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02311.rows), (517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02312.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02312.first_cover

end Block02305To02313

namespace Block02313To02321

def models : List (Nat × Rows) := [(519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02313.rows), (520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02314.rows), (522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02315.rows), (528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02316.rows), (535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02317.rows), (544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02318.rows), (546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02319.rows), (547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02320.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02320.first_cover

end Block02313To02321


def models : List (Nat × Rows) := (((Block02257To02265.models ++ Block02265To02273.models) ++ (Block02273To02281.models ++ Block02281To02289.models)) ++ ((Block02289To02297.models ++ Block02297To02305.models) ++ (Block02305To02313.models ++ Block02313To02321.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block02257To02265.indexed_dispositions Block02265To02273.indexed_dispositions) (DispositionBank.append Block02273To02281.indexed_dispositions Block02281To02289.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block02289To02297.indexed_dispositions Block02297To02305.indexed_dispositions) (DispositionBank.append Block02305To02313.indexed_dispositions Block02313To02321.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02257To02321
