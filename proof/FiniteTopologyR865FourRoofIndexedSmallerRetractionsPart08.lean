module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor19
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor01
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor18
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor12
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor20
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part03
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor17

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part08
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (8240, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19.r174.source),
  (8241, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19.r175.source),
  (8277, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r176.source),
  (8281, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r179.source),
  (8283, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r181.source),
  (8284, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r182.source),
  (8287, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r184.source),
  (8289, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r185.source),
  (8307, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r186.source),
  (8309, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r187.source),
  (8311, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r188.source),
  (8314, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor12.r189.source),
  (8315, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r190.source),
  (8349, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r192.source),
  (8353, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17.r193.source),
  (8354, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17.r194.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19.r174_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19.r175_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r176_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r179_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r181_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01.r182_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r184_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r185_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r186_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r187_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18.r188_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor12.r189_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r190_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03.r192_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17.r193_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17.r194_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part08
