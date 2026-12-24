module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor06
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor07
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor05
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part01
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor09

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part05
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (3405, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06.r102.source),
  (3835, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07.r109.source),
  (3930, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06.r110.source),
  (4009, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r111.source),
  (4312, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07.r112.source),
  (4457, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06.r113.source),
  (4626, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r114.source),
  (4677, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r115.source),
  (4691, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r116.source),
  (4834, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r117.source),
  (4866, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r118.source),
  (4876, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r119.source),
  (5099, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r120.source),
  (5149, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r121.source),
  (6097, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r122.source),
  (6101, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r125.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06.r102_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07.r109_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06.r110_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05.r111_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07.r112_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06.r113_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r114_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r115_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r116_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r117_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r118_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r119_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r120_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r121_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r122_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r125_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part05
