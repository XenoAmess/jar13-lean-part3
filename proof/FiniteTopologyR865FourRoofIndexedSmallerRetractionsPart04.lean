module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor20
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor22
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor02
public import FiniteTopologyR865OriginalElevenRoofFourCheckedRetractions00Part01
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor03
public import FiniteTopologyR865OriginalElevenRoofFourReusedTenDonor07

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part04
open Topology
universe u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def models : List (Nat × Rows) := [
  (3060, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r080.source),
  (3061, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r081.source),
  (3062, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r082.source),
  (3064, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r083.source),
  (3216, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r088.source),
  (3219, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r090.source),
  (3220, FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r091.source),
  (3227, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r093.source),
  (3239, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r094.source),
  (3241, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r095.source),
  (3242, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r096.source),
  (3259, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r097.source),
  (3336, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r098.source),
  (3348, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r099.source),
  (3350, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r100.source),
  (3374, FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07.r101.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r080_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r081_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r082_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20.r083_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r088_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r090_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01.r091_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r093_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r094_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r095_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22.r096_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03.r097_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r098_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r099_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02.r100_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .mixedDenied FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07.r101_denies

theorem count : models.length = 16 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedSmallerRetractions.Part04
