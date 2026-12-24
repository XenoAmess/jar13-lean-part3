module

public import FiniteTopologyR865OriginalExtraMaxima7Cover
public import FiniteTopologyR490FloorCoreSoundness
public import FiniteTopologyR490FloorMaxima

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology ObstructionStructure R490FloorChecks WeakDeletionLevelLayouts
open WeakDeletionAddSixTwoBeatSmall

def original308StructuralSkip (r : Rows) : Bool :=
  coreRejected 11 3 8 7 r || originalSmallSourceRows7.contains r || originalExtraMaxima7Check r

theorem original308_structural_skip_false {r : Rows} (listed : r ∈ layouts 3 0 8)
    (sorted : minimaDegreeSorted 11 3 r = true)
    (seed : StrictOrder 11 r)
    (base : CategoryOrder seed) (reaches : ∀ y, (comparabilitySetoid (CategoryOrder seed)).r y base)
    (core : NoBeat (CategoryOrder seed)) (maximaCount : (maxima (CategoryOrder seed)).card = 8)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder seed)) 7) :
    original308StructuralSkip r = false := by
  have gate := coreValid (a := 7) seed (by decide) sorted
    ((R490FloorChecks.maxCount_eq seed).trans maximaCount) core base reaches ordinary
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [original308StructuralSkip, gate, Bool.false_or, Bool.or_eq_true] at hit
  rcases hit with small | extra
  · have length : r.length = 11 := by
      obtain ⟨lowerRows, _, presented⟩ := List.mem_flatMap.mp listed
      obtain ⟨tops, _, rfl⟩ := List.mem_map.mp presented
      simp [rowsFromLower]
    have smallCover := original_small_source_cover_bank7 seed length (List.contains_iff_mem.mp small)
    exact ordinary.2 6 (by decide) smallCover
  · exact ordinary.2 6 (by decide) (original_cover_of_extraMaxima7Check seed extra)

def original308PendingRows : List Rows :=
  (layouts 3 0 8).filter fun r => !original308StructuralSkip r

theorem original308_structural_or_pending {r : Rows} (listed : r ∈ layouts 3 0 8) :
    original308StructuralSkip r = true ∨ r ∈ original308PendingRows := by
  cases h : original308StructuralSkip r
  · exact Or.inr (List.mem_filter.mpr ⟨listed, by simp [h]⟩)
  · exact Or.inl rfl

theorem original308_layout_count : (layouts 3 0 8).length = 165 := by decide +kernel

#print axioms original308_structural_skip_false
#print axioms original308_structural_or_pending
#print axioms original308_layout_count

end FiniteTopology.WeakDeletionAddSixTwoBeat
