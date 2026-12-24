module

public import FiniteTopologyR865FourRoofPendingLookupRows11
public import FiniteTopologyR865ElevenRoofFourMixedModel01023Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03555Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06351Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06487Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01031Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel10192Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01372Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00265Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01799Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel13752Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04022Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00370Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00438Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03757Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03207Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02965Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D074
open RoutedIndex
def models : List (Nat × Rows) := [(1023, Mixed.Model01023.rows), (3555, Mixed.Model03555.rows), (6351, Mixed.Model06351.rows), (6487, Mixed.Model06487.rows), (1031, Mixed.Model01031.rows), (10192, Mixed.Model10192.rows), (1372, Mixed.Model01372.rows), (265, Mixed.Model00265.rows), (1799, Mixed.Model01799.rows), (13752, Mixed.Model13752.rows), (4022, Mixed.Model04022.rows), (370, Mixed.Model00370.rows), (438, Mixed.Model00438.rows), (3757, Mixed.Model03757.rows), (3207, Mixed.Model03207.rows), (2965, Mixed.Model02965.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model01023.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03555.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06351.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06487.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01031.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model10192.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01372.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00265.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01799.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model13752.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04022.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00370.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00438.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03757.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03207.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02965.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D074

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
