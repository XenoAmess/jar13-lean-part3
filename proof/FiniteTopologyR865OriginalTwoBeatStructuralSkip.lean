module

public import FiniteTopologyR865Original308StructuralLayout

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology ObstructionStructure R490FloorChecks WeakDeletionLevelLayouts
open WeakDeletionAddSixTwoBeatSmall

def originalTwoBeatStructuralSkip (minima maxima : Nat) (r : Rows) : Bool :=
  coreRejected 11 minima maxima 7 r ||
    originalSmallSourceRows7.contains r || originalExtraMaxima7Check r

theorem original_two_beat_structural_skip_false {minimaCount maximaCount : Nat} {r : Rows}
    (length : r.length = 11) (sorted : minimaDegreeSorted 11 minimaCount r = true)
    (seed : StrictOrder 11 r)
    (base : CategoryOrder seed) (reaches : ∀ y, (comparabilitySetoid (CategoryOrder seed)).r y base)
    (core : NoBeat (CategoryOrder seed)) (maxCount : (maxima (CategoryOrder seed)).card = maximaCount)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder seed)) 7) :
    originalTwoBeatStructuralSkip minimaCount maximaCount r = false := by
  have gate := coreValid (a := 7) seed (by decide) sorted
    ((R490FloorChecks.maxCount_eq seed).trans maxCount) core base reaches ordinary
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [originalTwoBeatStructuralSkip, gate, Bool.false_or, Bool.or_eq_true] at hit
  rcases hit with small | extra
  · exact ordinary.2 6 (by decide)
      (original_small_source_cover_bank7 seed length (List.contains_iff_mem.mp small))
  · exact ordinary.2 6 (by decide) (original_cover_of_extraMaxima7Check seed extra)

theorem original_two_beat_308_structural_skip_eq (r : Rows) :
    originalTwoBeatStructuralSkip 3 8 r = original308StructuralSkip r := rfl

#print axioms original_two_beat_structural_skip_false
#print axioms original_two_beat_308_structural_skip_eq

end FiniteTopology.WeakDeletionAddSixTwoBeat