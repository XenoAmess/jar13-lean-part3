module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologySmallLSCoreReduction

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology

/-- A row-level beat certificate transports any categorical open cover
between the full order and its checked deletion at the same subdivision. -/
theorem cover_iff_certified_beat_deletion {n : Nat} {r q : Rows}
    (full : StrictOrder (n+1) r) (retained : StrictOrder n q) (removed anchor : Fin (n+1))
    (witness : (strict r removed anchor = true ∧
      ∀ j : Fin (n+1), strict r removed j = true → leEncoded r anchor j = true) ∨
      (strict r anchor removed = true ∧
      ∀ j : Fin (n+1), strict r j removed = true → leEncoded r j anchor = true))
    (agrees : ∀ a b : Fin n, strict q a b =
      strict r (removed.succAbove a) (removed.succAbove b))
    (k s : Nat) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder full) k)) s ↔
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder retained) k)) s := by
  have beat : UpBeat (show CategoryOrder full from removed) ∨
      DownBeat (show CategoryOrder full from removed) := by
    rcases witness with ⟨lt,least⟩ | ⟨lt,greatest⟩
    · exact Or.inl ⟨anchor,lt,fun w h => (leEncoded_iff full _ _).mp (least w h)⟩
    · exact Or.inr ⟨anchor,lt,fun w h => (leEncoded_iff full _ _).mp (greatest w h)⟩
  obtain ⟨path⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat k
  let label := iteratedSubdivision_congr (chosenLabelDeleteIso full retained removed agrees) k
  exact ⟨fun cover => (cover.of_homotopyEquiv path.symm).of_homeomorph (lowerSetHomeomorph label),
    fun cover => (cover.of_homeomorph (lowerSetHomeomorph label.symm)).of_homotopyEquiv path⟩

#print axioms cover_iff_certified_beat_deletion

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame