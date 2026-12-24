module

public import FiniteTopologyR865FourRoofPendingLookupRows13
public import FiniteTopologyR865ElevenRoofFourMixedModel16339Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16285Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02494Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16337Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel16323Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18823Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18827Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel02492Terminal
public import FiniteTopologyR865ElevenRoofFourMixedModel18950Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace FixedRows.D170
open RoutedIndex
def models : List (Nat × Rows) := [(16339, Mixed.Model16339.rows), (16285, Mixed.Model16285.rows), (2494, Mixed.Model02494.rows), (16337, Mixed.Model16337.rows), (16323, Mixed.Model16323.rows), (18823, Mixed.Model18823.rows), (18827, Mixed.Model18827.rows), (2492, Mixed.Model02492.rows), (18950, Mixed.Model18950.rows)]
theorem complete : DispositionBank.{u} models := by
  intro i row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ModelDisposition.mixedDenied Mixed.Model16339.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16285.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02494.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16337.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model16323.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18823.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18827.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model02492.denies_at_original_order
  · exact ModelDisposition.mixedDenied Mixed.Model18950.denies_at_original_order
#print axioms complete

theorem rows_eq : table.rows = models := rfl
theorem sound : Tree.Sound.{u} table := by
  apply Tree.sound_of_bank
  rw [rows_eq]
  exact complete
#print axioms rows_eq
#print axioms sound
end FixedRows.D170

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
