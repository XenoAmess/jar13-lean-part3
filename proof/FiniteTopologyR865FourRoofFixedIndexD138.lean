module

public import FiniteTopologyR865FourRoofPendingLookupRows12
public import FiniteTopologyR865ElevenRoofFourMixedModel02515Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03590Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18687Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08208Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08663Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03245Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02948Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14263Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03072Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03423Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14297Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08479Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08539Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02947Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14199Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08476Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D138
open RoutedIndex
def models : List (Nat × Rows) := [(2515, Mixed.Model02515.rows), (3590, Mixed.Model03590.rows), (18687, Mixed.Model18687.rows), (8208, Mixed.Model08208.rows), (8663, Mixed.Model08663.rows), (3245, Mixed.Model03245.rows), (2948, Mixed.Model02948.rows), (14263, Mixed.Model14263.rows), (3072, Mixed.Model03072.rows), (3423, Mixed.Model03423.rows), (14297, Mixed.Model14297.rows), (8479, Mixed.Model08479.rows), (8539, Mixed.Model08539.rows), (2947, Mixed.Model02947.rows), (14199, Mixed.Model14199.rows), (8476, Mixed.Model08476.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model02515.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03590.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18687.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08208.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08663.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03245.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02948.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14263.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03072.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03423.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14297.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08479.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08539.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02947.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14199.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08476.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D138

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
