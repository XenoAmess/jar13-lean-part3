module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor09
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor11
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part02
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor12
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor20
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor22

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part06
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (6102, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r126.source),
  (6107, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r127.source),
  (6108, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r128.source),
  (6110, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r129.source),
  (6117, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r130.source),
  (6125, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r131.source),
  (6145, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r132.source),
  (6166, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r133.source),
  (6350, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r135.source),
  (6357, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r136.source),
  (6360, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r137.source),
  (6595, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor12.r138.source),
  (6596, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r139.source),
  (6618, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r141.source),
  (6625, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r142.source),
  (6696, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r145.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r126_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r127_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r128_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09.r129_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r130_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11.r131_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r132_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r133_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r135_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r136_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r137_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor12.r138_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r139_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r141_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02.r142_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r145_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part06
