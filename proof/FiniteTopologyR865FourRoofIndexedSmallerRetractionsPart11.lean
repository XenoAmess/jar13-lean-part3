module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part03
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor09
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor19
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor15
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor01
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor18
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor17

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part11
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (11564, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r241.source),
  (11568, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r242.source),
  (11635, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r243.source),
  (11671, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r244.source),
  (13496, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r247.source),
  (13497, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r248.source),
  (13653, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r249.source),
  (14113, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19.r251.source),
  (14135, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r252.source),
  (14150, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r253.source),
  (14151, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r254.source),
  (14152, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r255.source),
  (14162, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r256.source),
  (14165, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r258.source),
  (14173, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r259.source),
  (14196, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17.r260.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r241_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r242_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r243_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r244_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r247_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r248_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r249_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19.r251_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r252_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r253_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r254_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15.r255_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r256_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r258_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r259_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17.r260_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part11
