module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor11
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor03
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part00
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor04
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor08
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor00
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part01
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor10
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor05

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part02
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (1804, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r042.source),
  (1806, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r043.source),
  (1822, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r044.source),
  (1832, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r045.source),
  (1834, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r046.source),
  (1882, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r047.source),
  (1883, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r048.source),
  (1893, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r049.source),
  (1897, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r050.source),
  (1898, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r051.source),
  (1924, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r052.source),
  (1928, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r053.source),
  (1929, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r054.source),
  (1936, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r055.source),
  (1973, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r056.source),
  (2248, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r057.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r042_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r043_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r044_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r045_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r046_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r047_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04.r048_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r049_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r050_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r051_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08.r052_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00.r053_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r054_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10.r055_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00.r056_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r057_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part02
