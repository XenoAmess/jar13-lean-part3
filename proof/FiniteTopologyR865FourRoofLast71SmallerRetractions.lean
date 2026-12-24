module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenRoofFourMixedDonor01Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor02Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor03Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor04Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor05Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor06Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor07Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor08Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor09Terminal
public import FiniteTopologyR865ElevenRoofFourMixedDonor10Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FinalSmallRetractions
open R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

namespace Slice01

def r005 : Route := ⟨[1536, 1920, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 15, 15, 15, 15],[7, 8, 9, 10, 1, 2, 3, 5],[4, 4, 5, 6, 7, 7, 7, 0, 1, 2, 3]⟩

theorem r005_denies (order : StrictOrder 11 r005.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r005 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01.denies_at_original_order order

def models : List (Nat × Rows) := [(155, r005.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r005_denies

#print axioms r005_denies
#print axioms complete
end Slice01

namespace Slice02

def r008 : Route := ⟨[1536, 1920, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15],[7, 8, 10, 9, 3, 1, 2, 5],[5, 5, 6, 4, 7, 7, 7, 0, 1, 3, 2]⟩

theorem r008_denies (order : StrictOrder 11 r008.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r008 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02.denies_at_original_order order

def models : List (Nat × Rows) := [(165, r008.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r008_denies

#print axioms r008_denies
#print axioms complete
end Slice02

namespace Slice03

def r006 : Route := ⟨[1536, 1408, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[6, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r006_denies (order : StrictOrder 11 r006.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r006 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r007 : Route := ⟨[1536, 1920, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[3, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r007_denies (order : StrictOrder 11 r007.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r007 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r031 : Route := ⟨[1792, 1792, 1792, 1792, 1984, 1984, 1792, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[8, 9, 10, 0, 1, 2, 3, 5],[3, 4, 5, 6, 7, 7, 7, 7, 0, 1, 2]⟩

theorem r031_denies (order : StrictOrder 11 r031.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r031 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r032 : Route := ⟨[1792, 1792, 1792, 1792, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[8, 9, 10, 0, 1, 2, 3, 5],[3, 4, 5, 6, 7, 7, 7, 7, 0, 1, 2]⟩

theorem r032_denies (order : StrictOrder 11 r032.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r032 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r033 : Route := ⟨[1664, 1664, 1664, 1664, 1856, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 9, 10, 0, 1, 2, 3, 5],[3, 4, 5, 6, 7, 7, 7, 0, 7, 1, 2]⟩

theorem r033_denies (order : StrictOrder 11 r033.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r033 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r038 : Route := ⟨[1536, 1920, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[3, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r038_denies (order : StrictOrder 11 r038.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r038 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r039 : Route := ⟨[1536, 1408, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[5, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r039_denies (order : StrictOrder 11 r039.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r039 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r040 : Route := ⟨[1536, 1920, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[3, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r040_denies (order : StrictOrder 11 r040.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r040 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r123 : Route := ⟨[1536, 1920, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[3, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r123_denies (order : StrictOrder 11 r123.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r123 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r124 : Route := ⟨[1536, 1408, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[4, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r124_denies (order : StrictOrder 11 r124.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r124 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def r246 : Route := ⟨[1536, 1984, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7],[7, 8, 10, 1, 2, 3, 4, 5],[3, 3, 4, 5, 6, 7, 2, 0, 1, 2, 2]⟩

theorem r246_denies (order : StrictOrder 11 r246.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r246 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03.denies_at_original_order order

def models : List (Nat × Rows) := [(156, r006.source), (160, r007.source), (479, r031.source), (489, r032.source), (607, r033.source), (1787, r038.source), (1788, r039.source), (1791, r040.source), (6098, r123.source), (6099, r124.source), (13494, r246.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r006_denies
  · exact ModelDisposition.mixedDenied r007_denies
  · exact ModelDisposition.mixedDenied r031_denies
  · exact ModelDisposition.mixedDenied r032_denies
  · exact ModelDisposition.mixedDenied r033_denies
  · exact ModelDisposition.mixedDenied r038_denies
  · exact ModelDisposition.mixedDenied r039_denies
  · exact ModelDisposition.mixedDenied r040_denies
  · exact ModelDisposition.mixedDenied r123_denies
  · exact ModelDisposition.mixedDenied r124_denies
  · exact ModelDisposition.mixedDenied r246_denies

#print axioms r006_denies
#print axioms r007_denies
#print axioms r031_denies
#print axioms r032_denies
#print axioms r033_denies
#print axioms r038_denies
#print axioms r039_denies
#print axioms r040_denies
#print axioms r123_denies
#print axioms r124_denies
#print axioms r246_denies
#print axioms complete
end Slice03

namespace Slice04

def r144 : Route := ⟨[1920, 384, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 0, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r144_denies (order : StrictOrder 11 r144.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r144 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def r146 : Route := ⟨[1792, 1920, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r146_denies (order : StrictOrder 11 r146.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r146 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def r147 : Route := ⟨[1280, 1920, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r147_denies (order : StrictOrder 11 r147.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r147 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def r148 : Route := ⟨[1536, 1920, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r148_denies (order : StrictOrder 11 r148.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r148 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def r245 : Route := ⟨[1920, 1824, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 0, 2, 3, 4],[6, 8, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r245_denies (order : StrictOrder 11 r245.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r245 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def r250 : Route := ⟨[1920, 1856, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 0, 2, 3, 4],[6, 7, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r250_denies (order : StrictOrder 11 r250.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r250 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def r262 : Route := ⟨[1920, 1984, 1632, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 31, 63, 63],[9, 10, 7, 8, 6, 5, 0, 1, 3, 4],[6, 7, 8, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r262_denies (order : StrictOrder 11 r262.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r262 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor04.denies_at_original_order order

def models : List (Nat × Rows) := [(6694, r144.source), (6798, r146.source), (6804, r147.source), (6805, r148.source), (12731, r245.source), (13674, r250.source), (14206, r262.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r144_denies
  · exact ModelDisposition.mixedDenied r146_denies
  · exact ModelDisposition.mixedDenied r147_denies
  · exact ModelDisposition.mixedDenied r148_denies
  · exact ModelDisposition.mixedDenied r245_denies
  · exact ModelDisposition.mixedDenied r250_denies
  · exact ModelDisposition.mixedDenied r262_denies

#print axioms r144_denies
#print axioms r146_denies
#print axioms r147_denies
#print axioms r148_denies
#print axioms r245_denies
#print axioms r250_denies
#print axioms r262_denies
#print axioms complete
end Slice04

namespace Slice05

def r104 : Route := ⟨[1920, 1920, 384, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 6, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r104_denies (order : StrictOrder 11 r104.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r104 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r105 : Route := ⟨[1152, 1920, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r105_denies (order : StrictOrder 11 r105.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r105 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r107 : Route := ⟨[1280, 1920, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r107_denies (order : StrictOrder 11 r107.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r107 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r108 : Route := ⟨[1536, 1920, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r108_denies (order : StrictOrder 11 r108.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r108 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r158 : Route := ⟨[1920, 1920, 1728, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 9, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r158_denies (order : StrictOrder 11 r158.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r158 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r160 : Route := ⟨[1920, 1920, 1856, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r160_denies (order : StrictOrder 11 r160.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r160 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r205 : Route := ⟨[1920, 1920, 1760, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 9, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r205_denies (order : StrictOrder 11 r205.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r205 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r207 : Route := ⟨[1920, 1920, 1888, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r207_denies (order : StrictOrder 11 r207.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r207 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def r208 : Route := ⟨[1920, 1920, 1632, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 15, 55, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r208_denies (order : StrictOrder 11 r208.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r208 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor05.denies_at_original_order order

def models : List (Nat × Rows) := [(3536, r104.source), (3554, r105.source), (3749, r107.source), (3750, r108.source), (7111, r158.source), (7387, r160.source), (8472, r205.source), (8535, r207.source), (8553, r208.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r104_denies
  · exact ModelDisposition.mixedDenied r105_denies
  · exact ModelDisposition.mixedDenied r107_denies
  · exact ModelDisposition.mixedDenied r108_denies
  · exact ModelDisposition.mixedDenied r158_denies
  · exact ModelDisposition.mixedDenied r160_denies
  · exact ModelDisposition.mixedDenied r205_denies
  · exact ModelDisposition.mixedDenied r207_denies
  · exact ModelDisposition.mixedDenied r208_denies

#print axioms r104_denies
#print axioms r105_denies
#print axioms r107_denies
#print axioms r108_denies
#print axioms r158_denies
#print axioms r160_denies
#print axioms r205_denies
#print axioms r207_denies
#print axioms r208_denies
#print axioms complete
end Slice05

namespace Slice06

def r076 : Route := ⟨[1920, 1408, 384, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 1, 0, 3, 4],[7, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r076_denies (order : StrictOrder 11 r076.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r076 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r078 : Route := ⟨[1920, 896, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 2, 0, 3, 4],[7, 7, 6, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r078_denies (order : StrictOrder 11 r078.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r078 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r086 : Route := ⟨[1280, 1920, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 2, 1, 3, 4],[7, 7, 6, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r086_denies (order : StrictOrder 11 r086.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r086 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r087 : Route := ⟨[1792, 1920, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 2, 1, 3, 4],[7, 7, 6, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r087_denies (order : StrictOrder 11 r087.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r087 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r089 : Route := ⟨[768, 1920, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 2, 1, 3, 4],[7, 7, 6, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r089_denies (order : StrictOrder 11 r089.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r089 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r092 : Route := ⟨[1536, 1920, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 2, 1, 3, 4],[7, 7, 6, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r092_denies (order : StrictOrder 11 r092.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r092 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r151 : Route := ⟨[1920, 1408, 1856, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 1, 0, 3, 4],[7, 6, 8, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r151_denies (order : StrictOrder 11 r151.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r151 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r198 : Route := ⟨[1920, 1408, 1632, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 1, 0, 3, 4],[7, 6, 8, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r198_denies (order : StrictOrder 11 r198.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r198 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def r231 : Route := ⟨[1920, 1408, 2032, 2032, 1536, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 15, 63, 63],[10, 7, 8, 9, 5, 6, 1, 0, 2, 3],[7, 6, 8, 9, 4, 4, 5, 1, 2, 3, 0]⟩

theorem r231_denies (order : StrictOrder 11 r231.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r231 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor06.denies_at_original_order order

def models : List (Nat × Rows) := [(3053, r076.source), (3057, r078.source), (3212, r086.source), (3215, r087.source), (3218, r089.source), (3224, r092.source), (6903, r151.source), (8371, r198.source), (9567, r231.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r076_denies
  · exact ModelDisposition.mixedDenied r078_denies
  · exact ModelDisposition.mixedDenied r086_denies
  · exact ModelDisposition.mixedDenied r087_denies
  · exact ModelDisposition.mixedDenied r089_denies
  · exact ModelDisposition.mixedDenied r092_denies
  · exact ModelDisposition.mixedDenied r151_denies
  · exact ModelDisposition.mixedDenied r198_denies
  · exact ModelDisposition.mixedDenied r231_denies

#print axioms r076_denies
#print axioms r078_denies
#print axioms r086_denies
#print axioms r087_denies
#print axioms r089_denies
#print axioms r092_denies
#print axioms r151_denies
#print axioms r198_denies
#print axioms r231_denies
#print axioms complete
end Slice06

namespace Slice07

def r073 : Route := ⟨[384, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r073_denies (order : StrictOrder 11 r073.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r073 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r074 : Route := ⟨[1152, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r074_denies (order : StrictOrder 11 r074.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r074 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r084 : Route := ⟨[1280, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r084_denies (order : StrictOrder 11 r084.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r084 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r085 : Route := ⟨[1536, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r085_denies (order : StrictOrder 11 r085.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r085 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r140 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r140_denies (order : StrictOrder 11 r140.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r140 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r143 : Route := ⟨[1920, 1920, 1728, 2016, 2016, 1792, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 6, 5, 0, 1, 3, 4],[6, 7, 8, 8, 9, 5, 4, 3, 2, 0, 1]⟩

theorem r143_denies (order : StrictOrder 11 r143.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r143 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r149 : Route := ⟨[1920, 1920, 1856, 2016, 2016, 1792, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 6, 5, 0, 1, 3, 4],[6, 7, 8, 8, 9, 5, 4, 3, 2, 0, 1]⟩

theorem r149_denies (order : StrictOrder 11 r149.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r149 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r169 : Route := ⟨[1920, 1920, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r169_denies (order : StrictOrder 11 r169.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r169 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r191 : Route := ⟨[1920, 1920, 1888, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r191_denies (order : StrictOrder 11 r191.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r191 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r228 : Route := ⟨[1920, 1920, 2032, 2032, 1280, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 5, 4, 5, 3, 2, 0, 1]⟩

theorem r228_denies (order : StrictOrder 11 r228.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r228 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def r229 : Route := ⟨[1920, 1920, 2032, 2032, 1536, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 2, 0, 1]⟩

theorem r229_denies (order : StrictOrder 11 r229.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r229 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor07.denies_at_original_order order

def models : List (Nat × Rows) := [(2963, r073.source), (2975, r074.source), (3086, r084.source), (3102, r085.source), (6604, r140.source), (6658, r143.source), (6859, r149.source), (8207, r169.source), (8323, r191.source), (9500, r228.source), (9518, r229.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r073_denies
  · exact ModelDisposition.mixedDenied r074_denies
  · exact ModelDisposition.mixedDenied r084_denies
  · exact ModelDisposition.mixedDenied r085_denies
  · exact ModelDisposition.mixedDenied r140_denies
  · exact ModelDisposition.mixedDenied r143_denies
  · exact ModelDisposition.mixedDenied r149_denies
  · exact ModelDisposition.mixedDenied r169_denies
  · exact ModelDisposition.mixedDenied r191_denies
  · exact ModelDisposition.mixedDenied r228_denies
  · exact ModelDisposition.mixedDenied r229_denies

#print axioms r073_denies
#print axioms r074_denies
#print axioms r084_denies
#print axioms r085_denies
#print axioms r140_denies
#print axioms r143_denies
#print axioms r149_denies
#print axioms r169_denies
#print axioms r191_denies
#print axioms r228_denies
#print axioms r229_denies
#print axioms complete
end Slice07

namespace Slice08

def r171 : Route := ⟨[1408, 384, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 0, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r171_denies (order : StrictOrder 11 r171.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r171 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r173 : Route := ⟨[896, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r173_denies (order : StrictOrder 11 r173.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r173 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r177 : Route := ⟨[1280, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r177_denies (order : StrictOrder 11 r177.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r177 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r178 : Route := ⟨[1792, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r178_denies (order : StrictOrder 11 r178.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r178 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r180 : Route := ⟨[768, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r180_denies (order : StrictOrder 11 r180.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r180 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r183 : Route := ⟨[1536, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r183_denies (order : StrictOrder 11 r183.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r183 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r257 : Route := ⟨[1408, 1856, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r257_denies (order : StrictOrder 11 r257.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r257 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def r278 : Route := ⟨[1408, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 9, 9, 7, 63, 63, 63],[10, 7, 8, 9, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 1, 2, 3, 0]⟩

theorem r278_denies (order : StrictOrder 11 r278.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r278 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08.denies_at_original_order order

def models : List (Nat × Rows) := [(8236, r171.source), (8239, r173.source), (8278, r177.source), (8280, r178.source), (8282, r180.source), (8285, r183.source), (14163, r257.source), (16308, r278.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r171_denies
  · exact ModelDisposition.mixedDenied r173_denies
  · exact ModelDisposition.mixedDenied r177_denies
  · exact ModelDisposition.mixedDenied r178_denies
  · exact ModelDisposition.mixedDenied r180_denies
  · exact ModelDisposition.mixedDenied r183_denies
  · exact ModelDisposition.mixedDenied r257_denies
  · exact ModelDisposition.mixedDenied r278_denies

#print axioms r171_denies
#print axioms r173_denies
#print axioms r177_denies
#print axioms r178_denies
#print axioms r180_denies
#print axioms r183_denies
#print axioms r257_denies
#print axioms r278_denies
#print axioms complete
end Slice08

namespace Slice09

def r064 : Route := ⟨[1152, 1920, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r064_denies (order : StrictOrder 11 r064.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r064 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r065 : Route := ⟨[1536, 1920, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r065_denies (order : StrictOrder 11 r065.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r065 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r134 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 6, 5, 0, 1, 3, 4],[6, 7, 8, 8, 9, 5, 4, 3, 0, 1, 2]⟩

theorem r134_denies (order : StrictOrder 11 r134.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r134 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r164 : Route := ⟨[1920, 1920, 2016, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r164_denies (order : StrictOrder 11 r164.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r164 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r219 : Route := ⟨[1920, 1920, 2032, 2032, 1664, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 5, 4, 5, 3, 0, 1, 2]⟩

theorem r219_denies (order : StrictOrder 11 r219.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r219 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r220 : Route := ⟨[1920, 1920, 2032, 2032, 1152, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 5, 4, 5, 3, 0, 1, 2]⟩

theorem r220_denies (order : StrictOrder 11 r220.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r220 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r221 : Route := ⟨[1920, 1920, 2032, 2032, 1792, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r221_denies (order : StrictOrder 11 r221.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r221 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def r222 : Route := ⟨[1920, 1920, 2032, 2032, 1536, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 7, 15, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r222_denies (order : StrictOrder 11 r222.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r222 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09.denies_at_original_order order

def models : List (Nat × Rows) := [(2514, r064.source), (2549, r065.source), (6315, r134.source), (8103, r164.source), (8870, r219.source), (8877, r220.source), (8957, r221.source), (8966, r222.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r064_denies
  · exact ModelDisposition.mixedDenied r065_denies
  · exact ModelDisposition.mixedDenied r134_denies
  · exact ModelDisposition.mixedDenied r164_denies
  · exact ModelDisposition.mixedDenied r219_denies
  · exact ModelDisposition.mixedDenied r220_denies
  · exact ModelDisposition.mixedDenied r221_denies
  · exact ModelDisposition.mixedDenied r222_denies

#print axioms r064_denies
#print axioms r065_denies
#print axioms r134_denies
#print axioms r164_denies
#print axioms r219_denies
#print axioms r220_denies
#print axioms r221_denies
#print axioms r222_denies
#print axioms complete
end Slice09

namespace Slice10

def r103 : Route := ⟨[1152, 1920, 1920, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 55, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r103_denies (order : StrictOrder 11 r103.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r103 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor10.denies_at_original_order order

def r106 : Route := ⟨[1536, 1920, 1920, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 55, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r106_denies (order : StrictOrder 11 r106.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r106 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor10.denies_at_original_order order

def r154 : Route := ⟨[1920, 1920, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 55, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 9, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r154_denies (order : StrictOrder 11 r154.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r154 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor10.denies_at_original_order order

def r206 : Route := ⟨[1920, 1920, 1888, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 55, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r206_denies (order : StrictOrder 11 r206.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r206 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor10.denies_at_original_order order

def r235 : Route := ⟨[1920, 1920, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 55, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r235_denies (order : StrictOrder 11 r235.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r235 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor10.denies_at_original_order order

def r236 : Route := ⟨[1920, 1920, 1904, 2032, 1536, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 55, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r236_denies (order : StrictOrder 11 r236.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r236 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor10.denies_at_original_order order

def models : List (Nat × Rows) := [(3420, r103.source), (3589, r106.source), (6999, r154.source), (8500, r206.source), (9717, r235.source), (9726, r236.source)]

theorem complete : DispositionBank.{u} models := by
  intro i row mem
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied r103_denies
  · exact ModelDisposition.mixedDenied r106_denies
  · exact ModelDisposition.mixedDenied r154_denies
  · exact ModelDisposition.mixedDenied r206_denies
  · exact ModelDisposition.mixedDenied r235_denies
  · exact ModelDisposition.mixedDenied r236_denies

#print axioms r103_denies
#print axioms r106_denies
#print axioms r154_denies
#print axioms r206_denies
#print axioms r235_denies
#print axioms r236_denies
#print axioms complete
end Slice10

def models : List (Nat × Rows) := (((Slice01.models ++ Slice02.models) ++ (Slice03.models ++ (Slice04.models ++ Slice05.models))) ++ ((Slice06.models ++ Slice07.models) ++ (Slice08.models ++ (Slice09.models ++ Slice10.models))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append Slice01.complete Slice02.complete) (DispositionBank.append Slice03.complete (DispositionBank.append Slice04.complete Slice05.complete))) (DispositionBank.append (DispositionBank.append Slice06.complete Slice07.complete) (DispositionBank.append Slice08.complete (DispositionBank.append Slice09.complete Slice10.complete))))

theorem count : models.length = 71 := rfl

#print axioms complete
#print axioms count
end FinalSmallRetractions

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
