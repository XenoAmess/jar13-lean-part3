module

public import FiniteTopologyLSMarkedAtlasOneStep
public import FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySevenRegrowth436

open Topology WeakTwoIncidenceBlock

def parentRows (slot : Fin 2) : Rows :=
  if slot = 0 then [1016, 120, 904, 0, 0, 0, 0, 0, 0, 0, 1022]
  else [1016, 248, 776, 0, 0, 0, 0, 0, 0, 0, 1022]

abbrev sizes (slot : Fin 2) : Fin 2 → Nat := sharpTwoBlockSizes 7 (slot.val + 4)
abbrev Canonical (slot : Fin 2) : Type := Source (sizes slot)

local instance (slot : Fin 2) : Fintype (Canonical slot) :=
  inferInstanceAs (Fintype (Bool ⊕ (Fin 2 ⊕ Apex (sizes slot))))

local instance (slot : Fin 2) : DecidableEq (Canonical slot) :=
  inferInstanceAs (DecidableEq (Bool ⊕ (Fin 2 ⊕ Apex (sizes slot))))

local instance (slot : Fin 2) : DecidableRel ((· ≤ ·) : Canonical slot → Canonical slot → Prop) := by
  rintro (a|a|a) (b|b|b)
  all_goals change Decidable (WeakTwoIncidenceBlock.rel _ _)
  all_goals simp only [WeakTwoIncidenceBlock.rel]
  all_goals first | infer_instance | cases b <;> simp only [WeakTwoIncidenceBlock.Incident] <;> infer_instance

private def labels (slot : Fin 2) : Array (Canonical slot) :=
  let s := sizes slot
  #[origin s, hinge 0, hinge 1, center s] ++
    ((List.finRange (s 0)).map (fun p => apex (some ⟨0,p⟩))).toArray ++
    ((List.finRange (s 1)).map (fun p => apex (some ⟨1,p⟩))).toArray ++
    #[WeakTwoIncidenceBlock.mark s]

private def named (slot : Fin 2) (i : Fin 11) : Canonical slot :=
  (labels slot)[i.val]?.getD (WeakTwoIncidenceBlock.mark (sizes slot))

theorem parentRows_valid (slot : Fin 2) : orderCheck 11 (parentRows slot) = true := by
  fin_cases slot <;> decide +kernel

def parentOrder (slot : Fin 2) : StrictOrder 11 (parentRows slot) :=
  orderCheck_sound (parentRows_valid slot)

private theorem named_injective (slot : Fin 2) :
    ∀ x y : Fin 11, named slot x = named slot y → x = y := by
  fin_cases slot <;> decide +kernel

private theorem named_surjective (slot : Fin 2) :
    ∀ p : Canonical slot, ∃ x : Fin 11, named slot x = p := by
  fin_cases slot <;> decide +kernel

private theorem named_rel_check (slot : Fin 2) :
    ∀ x y : Fin 11, named slot x ≤ named slot y ↔
      (x = y ∨ strict (parentRows slot) x y = true) := by
  fin_cases slot <;> decide +kernel

private theorem named_mark (slot : Fin 2) :
    named slot (Fin.last 10) = WeakTwoIncidenceBlock.mark (sizes slot) := by
  fin_cases slot <;> decide +kernel

theorem sharp_parent_rows (slot : Fin 2) :
    ∃ e : CategoryOrder (parentOrder slot) ≃o Canonical slot,
      e (Fin.last 10) = WeakTwoIncidenceBlock.mark (sizes slot) := by
  let e : CategoryOrder (parentOrder slot) ≃ Canonical slot :=
    Equiv.ofBijective (named slot) ⟨named_injective slot, named_surjective slot⟩
  exact ⟨⟨e, fun {x y} => named_rel_check slot x y⟩, named_mark slot⟩

theorem recognizes_parent (slot : Fin 2)
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 11)
    {i j : Nat} (profile : HasAtlasProfile M 7 i (slot.val + 4) j) :
    ∃ iso : CategoryOrder (parentOrder slot) ≃o M.Point, iso (Fin.last 10) = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have drop : slot.val + 4 < 7 := by have := slot.isLt; omega
  obtain ⟨_, _, connected, actual⟩ := profile
  obtain ⟨weak, before, after⟩ := actual.holds
  obtain ⟨iso, pin⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical
    (P := M.Point) weak M.mark ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
    (by decide) drop before.1 after.1 (by omega)
  obtain ⟨label, mark⟩ := sharp_parent_rows slot
  exact ⟨label.trans iso, (congrArg iso mark).trans pin⟩

private theorem canonical_profile (slot : Fin 2) :
    ∃ M : MarkedOrder.{0}, Nat.card M.Point = 11 ∧ HasAtlasProfile M 7 1 (slot.val + 4) 1 := by
  have largest : sizes slot 0 = slot.val + 3 := by
    fin_cases slot <;> decide +kernel
  have bounded : ∀ i, sizes slot i ≤ slot.val + 3 := by
    intro i
    fin_cases slot <;> fin_cases i <;> decide +kernel
  have sum : ∑ i, sizes slot i = 6 := by
    fin_cases slot <;> decide +kernel
  have room : slot.val + 3 < ∑ i, sizes slot i := by rw [sum]; have := slot.isLt; omega
  have equality : slot.val + 3 + 1 = slot.val + 4 := by omega
  have known : ConnectedWeakTwoShallowDropAt 11 7 (slot.val + 4) := by
    simpa only [sum, WeakTwoIncidenceBlock.apexCount, equality] using
      WeakTwoIncidenceBlock.transition (sizes slot) 0 largest bounded (by omega) room
  obtain ⟨P, order, enum, deq, mark, size, connected, weak, before, after⟩ := known
  have drop : slot.val + 4 < 7 := by have := slot.isLt; omega
  have nonTwo : slot.val + 4 ≠ 2 := by omega
  exact ⟨⟨P, order, mark⟩, size,
    fun eq => (Nat.ne_of_gt drop) (congrArg Prod.fst eq), inferInstance,
    orderComponentCount_eq_one_of_connected mark connected, enum, deq, weak, before,
    by simpa only [if_neg nonTwo] using after⟩

theorem parent_profile (slot : Fin 2) :
    HasAtlasProfile (ofRows (parentOrder slot) (Fin.last 10)) 7 1 (slot.val + 4) 1 := by
  obtain ⟨M, size, profile⟩ := canonical_profile slot
  have saved := profile
  obtain ⟨_, finite, _⟩ := profile
  letI : Finite M.Point := finite
  obtain ⟨iso, pin⟩ := recognizes_parent slot M size saved
  have back : iso.symm M.mark = Fin.last 10 := iso.symm_apply_eq.mpr pin.symm
  letI : Finite (ofRows (parentOrder slot) (Fin.last 10)).Point := inferInstanceAs (Finite (Fin 11))
  exact saved.of_orderIso (N := ofRows (parentOrder slot) (Fin.last 10)) iso.symm back

theorem on_original_parent (slot : Fin 2) (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {i j : Nat}
    (profile : HasAtlasProfile M 7 i (slot.val + 4) j)
    (reducible : ¬ NoSameColorBeat (fun y : M.Point => y = M.mark)) :
    ∃ d ∈ markedBeatInsertionDescriptors (parentRows slot) (Fin.last 10),
      ∃ order : StrictOrder 12 (appendDownUp 11 (parentRows slot) d),
        ∃ iso : CategoryOrder order ≃o M.Point, iso (Fin.last 10).castSucc = M.mark := by
  let models : List (Rows × Fin 11) := [(parentRows slot, Fin.last 10)]
  have previous (K : MarkedOrder.{0}) [Finite K.Point] (oldSize : Nat.card K.Point = 11)
      (oldProfile : HasAtlasProfile K 7 i (slot.val + 4) j) :
      ∃ m ∈ models, ∃ old : StrictOrder 11 m.1,
        ∃ iso : CategoryOrder old ≃o K.Point, iso m.2 = K.mark := by
    obtain ⟨iso, pin⟩ := recognizes_parent slot K oldSize oldProfile
    exact ⟨(parentRows slot, Fin.last 10), List.mem_singleton_self _, parentOrder slot, iso, pin⟩
  obtain ⟨m, hm, d, hd, order, iso, pin⟩ :=
    atlas_exists_oneStep_of_reducible previous M (n := 11) size profile reducible
  have identifiable : m = (parentRows slot, Fin.last 10) := List.mem_singleton.mp hm
  subst m
  exact ⟨d, hd, order, iso, pin⟩

#print axioms sharp_parent_rows
#print axioms recognizes_parent
#print axioms parent_profile
#print axioms on_original_parent

end FiniteTopology.MarkedOrder.TwelveOrdinarySevenRegrowth436
