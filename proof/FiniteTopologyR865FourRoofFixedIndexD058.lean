module

public import FiniteTopologyR865FourRoofPendingLookupRows10
public import FiniteTopologyR865ElevenRoofFourMixedModel14953Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel06405Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel00404Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel15170Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel12043Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel10861Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18604Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05478Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel01056Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel17137Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16661Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05021Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18598Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04218Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel13607Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04215Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D058
open RoutedIndex
def models : List (Nat × Rows) := [(14953, Mixed.Model14953.rows), (6405, Mixed.Model06405.rows), (404, Mixed.Model00404.rows), (15170, Mixed.Model15170.rows), (12043, Mixed.Model12043.rows), (10861, Mixed.Model10861.rows), (18604, Mixed.Model18604.rows), (5478, Mixed.Model05478.rows), (1056, Mixed.Model01056.rows), (17137, Mixed.Model17137.rows), (16661, Mixed.Model16661.rows), (5021, Mixed.Model05021.rows), (18598, Mixed.Model18598.rows), (4218, Mixed.Model04218.rows), (13607, Mixed.Model13607.rows), (4215, Mixed.Model04215.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model14953.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model06405.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model00404.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model15170.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model12043.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model10861.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18604.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05478.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model01056.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model17137.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16661.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05021.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18598.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04218.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model13607.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04215.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D058

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
