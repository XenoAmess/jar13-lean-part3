module

public import FiniteTopologyR865FourRoofPendingLookupRows11
public import FiniteTopologyR865ElevenRoofFourMixedModel03343Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03360Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01863Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03054Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03234Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel12712Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06695Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00145Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00054Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00333Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03537Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06632Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04099Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06852Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16805Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02976Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D106
open RoutedIndex
def models : List (Nat × Rows) := [(3343, Mixed.Model03343.rows), (3360, Mixed.Model03360.rows), (1863, Mixed.Model01863.rows), (3054, Mixed.Model03054.rows), (3234, Mixed.Model03234.rows), (12712, Mixed.Model12712.rows), (6695, Mixed.Model06695.rows), (145, Mixed.Model00145.rows), (54, Mixed.Model00054.rows), (333, Mixed.Model00333.rows), (3537, Mixed.Model03537.rows), (6632, Mixed.Model06632.rows), (4099, Mixed.Model04099.rows), (6852, Mixed.Model06852.rows), (16805, Mixed.Model16805.rows), (2976, Mixed.Model02976.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model03343.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03360.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01863.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03054.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03234.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model12712.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06695.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00145.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00054.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00333.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03537.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06632.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04099.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06852.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16805.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02976.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D106

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
