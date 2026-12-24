module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part00
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor08
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor00
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor10
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor03
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor05
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor11

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part01
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (286, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r020.source),
  (288, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r021.source),
  (301, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r022.source),
  (305, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r023.source),
  (306, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r024.source),
  (343, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r025.source),
  (347, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r026.source),
  (349, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r027.source),
  (364, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r028.source),
  (412, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r029.source),
  (414, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r030.source),
  (1030, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r034.source),
  (1060, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r035.source),
  (1112, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r036.source),
  (1783, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r037.source),
  (1794, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r041.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r020_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r021_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r022_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r023_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r024_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r025_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r026_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r027_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r028_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r029_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r030_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r034_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r035_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r036_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r037_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r041_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part01
