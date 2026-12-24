module

public import FiniteTopologyR865NineSurvivorActualAssembly
public import FiniteTopologyR865OriginalNineTargetFirstCoverSemantics
public import FiniteTopologyR865NineOriginalRosterRows

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure


universe u

def OriginalNineRowDisposition (r : Rows) : Prop :=
  r = R865ExceptionalNineFirstLoss.exceptionalRows ∨
  NineTargetDepth.heightOneCheck r = true ∨
  ∀ order : StrictOrder 9 r,
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2

def OriginalNineDispositionAt (i : Nat) : Prop :=
  ∀ r, originalNineRows[i]? = some r → OriginalNineRowDisposition r

private theorem relabel_nine_rows {Q : Type u} [PartialOrder Q] {r s : Rows}
    (same : r = s) (order : StrictOrder 9 r) (labels : CategoryOrder order ≃o Q) :
    ∃ target : StrictOrder 9 s, Nonempty (CategoryOrder target ≃o Q) := by
  subst s
  exact ⟨order, ⟨labels⟩⟩

theorem exceptional_nine_of_original_dispositions
    (covers : ∀ (Q : Type u) [PartialOrder Q] [Fintype Q],
      Fintype.card Q = 9 → NoBeat Q →
      (∃ base : Q, ∀ x, Relation.ReflTransGen (fun a b : Q => a ≤ b ∨ b ≤ a) x base) →
      ∃ r ∈ originalNineRows, ∃ order : StrictOrder 9 r, Nonempty (Q ≃o CategoryOrder order))
    (dispositions : ∀ i < originalNineRows.size, OriginalNineDispositionAt i) :
    ExceptionalNineSurvivorClassification.{u} := by
  intro Q _ _ _ size conn noBeat tall missing
  obtain ⟨base⟩ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, listed, ord, ⟨labels⟩⟩ :=
    covers Q size noBeat ⟨base, (orderComponentCount_eq_one_iff_connected base).mp conn⟩
  obtain ⟨i, bound, equality⟩ := Array.mem_iff_getElem.mp listed
  have found : originalNineRows[i]? = some r := by
    rw [Array.getElem?_eq_getElem bound, equality]
  rcases dispositions i bound r found with selected | low | cover
  · exact relabel_nine_rows selected ord labels.symm
  · exact (tall fun a b c ab bc =>
      NineTargetDepth.height_of_check ord low (labels.strictMono ab) (labels.strictMono bc)).elim
  · exact (missing ((cover ord).of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr labels 1)))).elim

#print axioms exceptional_nine_of_original_dispositions

end FiniteTopology.R865SortedCorePrefix
