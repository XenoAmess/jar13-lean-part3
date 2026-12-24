module

public import FiniteTopologyR865DeepSixRepeatedMiddleGenericEncodedLayout
public import FiniteTopologyR865DeepSixRepeatedMiddleSevenPeakSourceFloor

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure WeakDeletionLevelLayouts

set_option maxRecDepth 25000
set_option maxHeartbeats 1600000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def HasRepeatedSupport (t : Nat) (base : List Nat) : Prop :=
  ∃ support ∈ [3,5,6], base = repeatedForkColumns t support

theorem repeated_support_labels {support : Nat} (listed : support ∈ [3,5,6]) :
    ∃ perm : Fin 3 ≃ Fin 3, ∀ i : Fin 13, support.testBit i.val = true ↔
      i.val = (perm 0).val ∨ i.val = (perm 1).val := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨Equiv.refl (Fin 3), by decide⟩
  · exact ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩
  · exact ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩

theorem repeated_shape337_floor {base top : List Nat} (repeated : HasRepeatedSupport 3 base)
    (ord : StrictOrder 13 (rowsFromLower 13 (base ++ top)))
    (fitted : ∀ col ∈ base ++ top, col < 64)
    (peaks : (maxima (CategoryOrder ord)).card = 7)
    (clean : NoBeat (CategoryOrder ord))
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (mark : CategoryOrder ord) (weak : IsWeakPoint mark)
    (connected : ∀ p, (comparabilitySetoid (CategoryOrder ord)).r p mark)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {p : CategoryOrder ord // p ≠ mark}) b) :
    4 ≤ b := by
  obtain ⟨support, listed, rfl⟩ := repeated
  obtain ⟨perm, bits⟩ := repeated_support_labels listed
  let g := layout_from_repeated_columns (t := 3) (k := 7) ord fitted peaks perm 0 bits
  have conn (p q : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r p q :=
    (comparabilitySetoid (CategoryOrder ord)).trans (connected p)
      ((comparabilitySetoid (CategoryOrder ord)).symm (connected q))
  exact g.repeated_middle_seven_peak_target_floor clean conn peaks ordinary mark weak after

#print axioms repeated_shape337_floor

theorem repeated_shape346_floor {base top : List Nat} (repeated : HasRepeatedSupport 4 base)
    (ord : StrictOrder 13 (rowsFromLower 13 (base ++ top)))
    (fitted : ∀ col ∈ base ++ top, col < 128)
    (peaks : (maxima (CategoryOrder ord)).card = 6)
    (clean : NoBeat (CategoryOrder ord))
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (mark : CategoryOrder ord) (weak : IsWeakPoint mark)
    (connected : ∀ p, (comparabilitySetoid (CategoryOrder ord)).r p mark)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {p : CategoryOrder ord // p ≠ mark}) b) :
    4 ≤ b := by
  obtain ⟨support, listed, rfl⟩ := repeated
  obtain ⟨perm, bits⟩ := repeated_support_labels listed
  let g := layout_from_repeated_columns (t := 4) (k := 6) ord fitted peaks perm 0 bits
  have conn (p q : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r p q :=
    (comparabilitySetoid (CategoryOrder ord)).trans (connected p)
      ((comparabilitySetoid (CategoryOrder ord)).symm (connected q))
  exact g.repeated_middle_target_floor clean conn peaks ordinary mark weak after

#print axioms repeated_shape346_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
