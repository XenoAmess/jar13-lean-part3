module

public import FiniteTopologyR865FourRoofPendingLookupRows12
public import FiniteTopologyR865ElevenRoofFourMixedModel07097Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03550Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03217Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel12793Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00175Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06808Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08248Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03109Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00283Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel07100Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06801Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel07238Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02550Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02517Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14119Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18261Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D122
open RoutedIndex
def models : List (Nat × Rows) := [(7097, Mixed.Model07097.rows), (3550, Mixed.Model03550.rows), (3217, Mixed.Model03217.rows), (12793, Mixed.Model12793.rows), (175, Mixed.Model00175.rows), (6808, Mixed.Model06808.rows), (8248, Mixed.Model08248.rows), (3109, Mixed.Model03109.rows), (283, Mixed.Model00283.rows), (7100, Mixed.Model07100.rows), (6801, Mixed.Model06801.rows), (7238, Mixed.Model07238.rows), (2550, Mixed.Model02550.rows), (2517, Mixed.Model02517.rows), (14119, Mixed.Model14119.rows), (18261, Mixed.Model18261.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model07097.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03550.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03217.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model12793.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00175.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06808.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08248.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03109.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00283.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model07100.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06801.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model07238.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02550.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02517.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14119.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18261.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D122

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
