module

public import FiniteTopologyR865FourRoofPendingLookupRows09
public import FiniteTopologyR865ElevenRoofFourMixedModel05575Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04965Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04868Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18000Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11480Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel10554Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04678Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04682Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11622Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel17810Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04655Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18013Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel09534Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11604Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11548Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04869Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D010
open RoutedIndex
def models : List (Nat × Rows) := [(5575, Mixed.Model05575.rows), (4965, Mixed.Model04965.rows), (4868, Mixed.Model04868.rows), (18000, Mixed.Model18000.rows), (11480, Mixed.Model11480.rows), (10554, Mixed.Model10554.rows), (4678, Mixed.Model04678.rows), (4682, Mixed.Model04682.rows), (11622, Mixed.Model11622.rows), (17810, Mixed.Model17810.rows), (4655, Mixed.Model04655.rows), (18013, Mixed.Model18013.rows), (9534, Mixed.Model09534.rows), (11604, Mixed.Model11604.rows), (11548, Mixed.Model11548.rows), (4869, Mixed.Model04869.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model05575.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04965.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04868.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18000.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11480.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model10554.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04678.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04682.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11622.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model17810.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04655.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18013.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model09534.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11604.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11548.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04869.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D010

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
