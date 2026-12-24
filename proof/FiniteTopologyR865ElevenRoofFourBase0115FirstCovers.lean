module

public import FiniteTopologyR865FourRoofFullProjectedBaseActualTransport
public import FiniteTopologyR865OriginalElevenRoofIndexedFirstCovers
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17130To17131
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17758To17759
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17610To17611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17186To17187
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17759To17760
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08686To08687
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17306To17307
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17305To17306
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17307To17308
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05341To05342

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0115

open Topology ObstructionStructure MaximalCensusReferee R865TallRoofPermutationRoute
open R865OriginalElevenRoofCovers
universe u

theorem indexed_first_covers :
    FirstCoverBank (links.map (fun entry => (entry.1, entry.2.model))) := by
  intro index row present
  simp only [links, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17130.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17758.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17610.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17186.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17759.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08686.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17306.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17305.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17307.first_cover
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05341.first_cover

/-- Every actual survivor over this full projected base has a first cover,
in either orientation of the survivor. -/
theorem first_cover_for_actual_survivor
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t)
    {lower : Fin 4 → Nat} (valid : BeatFreeMaximalAttachment 7 4 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 7 4 base lower))
    (labels : Nonempty (CategoryOrder order ≃o t) ∨ Nonempty ((CategoryOrder order)ᵒᵈ ≃o t))
    (bottom : 4 ≤ numericMinCount 7 base) (clean : NoBeat t) (tall : ¬ HeightLEOne t) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  rcases labels with direct | reverse
  · obtain ⟨direct⟩ := direct
    obtain ⟨_, _, listed, matched⟩ := covers_attachment valid order direct bottom clean tall
    exact first_cover_of_indexed_survivor path indexed_first_covers listed matched
  · obtain ⟨reverse⟩ := reverse
    have dualClean : NoBeat tᵒᵈ := fun y =>
      ⟨(clean (OrderDual.ofDual y)).2, (clean (OrderDual.ofDual y)).1⟩
    have dualTall : ¬ HeightLEOne tᵒᵈ := fun shallow => tall (fun _ _ _ ab bc => shallow bc ab)
    let dualLabels : CategoryOrder order ≃o tᵒᵈ := reverse.dual
    obtain ⟨_, row, listed, model, matched⟩ :=
      covers_attachment valid order dualLabels bottom dualClean dualTall
    have actual : TallRoofRelabeling.matches (n := 11) row t := by
      rcases matched with forward | backward
      · obtain ⟨forward⟩ := forward
        exact ⟨model, Or.inr ⟨forward.dual⟩⟩
      · obtain ⟨backward⟩ := backward
        exact ⟨model, Or.inl ⟨backward.dual⟩⟩
    exact first_cover_of_indexed_survivor path indexed_first_covers listed actual

#print axioms indexed_first_covers
#print axioms first_cover_for_actual_survivor

end FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0115
