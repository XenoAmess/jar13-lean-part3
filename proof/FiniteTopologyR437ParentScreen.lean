module

public import FiniteTopologyR437PairSound
public import FiniteTopologyR437ChartsSound
public import FiniteTopologyR437ScreenedRows

@[expose] public section

namespace FiniteTopology.R437
open Topology MarkedOrder.TwelveSevenThreeParentRegrowth.R441

/-- The exhaustive parent screen for the four fixed geometry bands.
Retained keys use the original R440 order, including their original labels. -/
theorem screen {row : Rows} (h : row ∈ originalR441Geometry) :
    row ∈ originalParentKeys ∨ ∀ o : StrictOrder 11 row,
      ¬ HasOrdinaryCategory (WithLowerSet (CategoryOrder o)) 7 := by
  rcases accounts row h with rest | ⟨w, pass⟩
  · rcases screenedToRoster row rest with keep | ⟨ms, pass⟩
    · exact Or.inl keep
    · exact Or.inr (charts_sound pass)
  · exact Or.inr (quick_sound pass)

#print axioms screen

end FiniteTopology.R437
