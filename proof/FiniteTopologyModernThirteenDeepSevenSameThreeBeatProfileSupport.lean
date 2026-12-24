module

public import FiniteTopologyModernThirteenDeepSevenSameExtremalProfiles
public import FiniteTopologyDeepEightRelabelIntermediate
public import FiniteTopologyModernSevenSameIntermediate1
public import FiniteTopologyDeepEightMarkedScreen

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepEightCatalogue DeepEightSeedForms Topology DeepEightScreen WeakDeletionMaskedBeat
open TwelveDeepSevenSame

set_option maxHeartbeats 0
set_option maxRecDepth 28000

set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem append_profile {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (full : StrictOrder (n+1) (appendDownUp n r d)) (witness : d ∈ beatInsertionDescriptors n r)
    {w s a depth : Nat}
    (prior : OrderCategoryDepthAt (CategoryOrder (preInsertionOrder full)) w s a depth) :
    OrderCategoryDepthAt (CategoryOrder full) w s a depth := by
  obtain ⟨anchor, included⟩ := mem_beatInsertionDescriptors_iff_exists_at.mp witness
  have beat := (beatInsertionDescriptorsAt_dominated full included).isBeat
  let e := chosenLabelDeleteIso full (preInsertionOrder full) (Fin.last n) <| by
    intro x y
    simpa only [Fin.succAbove_last] using (appendDownUp_old_old r d x y).symm
  exact (orderCategoryDepthAt_iff_of_beatDeletion beat).mpr (prior.of_orderIso e.symm)

theorem three_insertion_profile {r : Nat} {a b c : DownUpDescriptor}
    (minimum : 5 ≤ r) (maximum : r ≤ 7)
    (first : a ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r))
    (second : b ∈ beatInsertionDescriptors 11 (appendDownUp 10 (rowsForSeed 7 r) a))
    (third : c ∈ beatInsertionDescriptors 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) a) b))
    (ord : StrictOrder 13
      (appendDownUp 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) a) b) c)) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 := by
  apply append_profile ord third
  apply append_profile _ second
  apply append_profile _ first
  exact extremal_seed_profile minimum maximum _

def encodedBeat (n : Nat) (r : Rows) (x d : Fin n) : Prop :=
  (strict r x d = true ∧ ∀ j : Fin n, strict r x j = true → d = j ∨ strict r d j = true) ∨
    (strict r d x = true ∧ ∀ j : Fin n, strict r j x = true → j = d ∨ strict r j d = true)

instance (n : Nat) (r : Rows) (x d : Fin n) : Decidable (encodedBeat n r x d) := by
  unfold encodedBeat
  infer_instance

theorem no_same_color_of_encoded {n : Nat} {r : Rows} (ord : StrictOrder n r) (pin : Fin n)
    (checked : ∀ x d : Fin n, x ≠ pin → d ≠ pin → ¬ encodedBeat n r x d) :
    NoSameColorBeat (fun p : CategoryOrder ord => p = pin) := by
  classical
  apply (noSameColorBeat_mark_iff (show CategoryOrder ord from pin)).mpr
  intro x d awayX awayD beat
  exact checked x d awayX awayD beat

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) (pin : Fin n) :
    Fintype {p : CategoryOrder ord // p ≠ pin} :=
  inferInstanceAs (Fintype {p : Fin n // p ≠ pin})

theorem assemble_actual {n : Nat} {r : Rows} (ord : StrictOrder n r) (pin : Fin n)
    (linked : orderComponentCount (CategoryOrder ord) = 1)
    (weak : maskedWeak (upperMasks n r) (lowerMasks n r) pin = true)
    (before : OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2)
    (after : OrderCategoryDepthAt {p : CategoryOrder ord // p ≠ pin} 2 2 7 1) :
    HasAtlasProfile (ofRows ord pin) 7 2 7 1 := by
  letI : Fintype (ofRows ord pin).Point := inferInstanceAs (Fintype (Fin n))
  letI : DecidableEq (ofRows ord pin).Point := inferInstanceAs (DecidableEq (Fin n))
  have point := (weakWithin_iff_isWeakPoint ord pin).mp
    ((greedyWeakCheck_iff ord List.nodup_range (fun _ hx => List.mem_range.mp hx) pin).mp
      ((maskedWeak_iff ord pin).mp weak))
  refine ⟨by decide, inferInstance, linked, ⟨inferInstance,inferInstance,point,before,after⟩⟩

#print axioms append_profile
#print axioms three_insertion_profile
#print axioms no_same_color_of_encoded
#print axioms assemble_actual

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

