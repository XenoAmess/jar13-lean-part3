module

public import FiniteTopologyR865FourRoofPendingLookupRows11
public import FiniteTopologyR865ElevenRoofFourMixedModel07656Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03745Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01784Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01125Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel14501Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06619Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03530Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01844Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00453Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06719Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel07499Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03087Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02964Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00193Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01827Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04019Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D090
open RoutedIndex
def models : List (Nat × Rows) := [(7656, Mixed.Model07656.rows), (3745, Mixed.Model03745.rows), (1784, Mixed.Model01784.rows), (1125, Mixed.Model01125.rows), (14501, Mixed.Model14501.rows), (6619, Mixed.Model06619.rows), (3530, Mixed.Model03530.rows), (1844, Mixed.Model01844.rows), (453, Mixed.Model00453.rows), (6719, Mixed.Model06719.rows), (7499, Mixed.Model07499.rows), (3087, Mixed.Model03087.rows), (2964, Mixed.Model02964.rows), (193, Mixed.Model00193.rows), (1827, Mixed.Model01827.rows), (4019, Mixed.Model04019.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model07656.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03745.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01784.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01125.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model14501.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06619.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03530.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01844.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00453.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06719.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model07499.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03087.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02964.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00193.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01827.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04019.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D090

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
