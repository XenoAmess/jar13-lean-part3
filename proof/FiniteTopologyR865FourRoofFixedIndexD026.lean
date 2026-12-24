module

public import FiniteTopologyR865FourRoofPendingLookupRows10
public import FiniteTopologyR865ElevenRoofFourMixedModel18001Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel17208Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel09173Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel09539Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11565Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11969Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11566Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel09167Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06324Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel17809Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05429Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05528Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04636Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel13537Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel11865Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01857Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D026
open RoutedIndex
def models : List (Nat × Rows) := [(18001, Mixed.Model18001.rows), (17208, Mixed.Model17208.rows), (9173, Mixed.Model09173.rows), (9539, Mixed.Model09539.rows), (11565, Mixed.Model11565.rows), (11969, Mixed.Model11969.rows), (11566, Mixed.Model11566.rows), (9167, Mixed.Model09167.rows), (6324, Mixed.Model06324.rows), (17809, Mixed.Model17809.rows), (5429, Mixed.Model05429.rows), (5528, Mixed.Model05528.rows), (4636, Mixed.Model04636.rows), (13537, Mixed.Model13537.rows), (11865, Mixed.Model11865.rows), (1857, Mixed.Model01857.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model18001.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model17208.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model09173.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model09539.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11565.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11969.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11566.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model09167.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06324.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model17809.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05429.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05528.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04636.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model13537.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model11865.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01857.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D026

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
