module

public import FiniteTopologyR865FourRoofPendingLookupRows12
public import FiniteTopologyR865ElevenRoofFourMixedModel08350Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14223Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03066Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08291Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14197Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03421Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08355Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08542Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08414Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08363Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08421Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08359Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08242Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel08201Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16364Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16325Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D154
open RoutedIndex
def models : List (Nat × Rows) := [(8350, Mixed.Model08350.rows), (14223, Mixed.Model14223.rows), (3066, Mixed.Model03066.rows), (8291, Mixed.Model08291.rows), (14197, Mixed.Model14197.rows), (3421, Mixed.Model03421.rows), (8355, Mixed.Model08355.rows), (8542, Mixed.Model08542.rows), (8414, Mixed.Model08414.rows), (8363, Mixed.Model08363.rows), (8421, Mixed.Model08421.rows), (8359, Mixed.Model08359.rows), (8242, Mixed.Model08242.rows), (8201, Mixed.Model08201.rows), (16364, Mixed.Model16364.rows), (16325, Mixed.Model16325.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model08350.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14223.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03066.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08291.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14197.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03421.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08355.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08542.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08414.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08363.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08421.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08359.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08242.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model08201.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16364.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16325.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D154

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
