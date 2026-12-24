module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part00
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor04
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor08
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor10
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor03
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor00

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part00
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (51, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r000.source),
  (52, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r001.source),
  (143, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r002.source),
  (148, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r003.source),
  (149, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r004.source),
  (166, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r009.source),
  (167, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r010.source),
  (185, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r011.source),
  (192, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r012.source),
  (195, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r013.source),
  (196, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r014.source),
  (198, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r015.source),
  (207, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r016.source),
  (275, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r017.source),
  (282, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r018.source),
  (285, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r019.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r000_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r001_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r002_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r003_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r004_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r009_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r010_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r011_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r012_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r013_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r014_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r015_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r016_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r017_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r018_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r019_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part00
