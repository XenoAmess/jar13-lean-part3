module

public import FiniteTopologyR865FourRoofPendingLookupRows10
public import FiniteTopologyR865ElevenRoofFourMixedModel17811Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05394Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05428Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel10048Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05426Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel09065Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel12271Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel17924Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel07585Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel09101Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel03298Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel05436Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel17833Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel15351Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel04619Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16967Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D042
open RoutedIndex
def models : List (Nat × Rows) := [(17811, Mixed.Model17811.rows), (5394, Mixed.Model05394.rows), (5428, Mixed.Model05428.rows), (10048, Mixed.Model10048.rows), (5426, Mixed.Model05426.rows), (9065, Mixed.Model09065.rows), (12271, Mixed.Model12271.rows), (17924, Mixed.Model17924.rows), (7585, Mixed.Model07585.rows), (9101, Mixed.Model09101.rows), (3298, Mixed.Model03298.rows), (5436, Mixed.Model05436.rows), (17833, Mixed.Model17833.rows), (15351, Mixed.Model15351.rows), (4619, Mixed.Model04619.rows), (16967, Mixed.Model16967.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model17811.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05394.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05428.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model10048.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05426.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model09065.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model12271.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model17924.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model07585.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model09101.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model03298.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model05436.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model17833.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model15351.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model04619.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16967.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D042

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
