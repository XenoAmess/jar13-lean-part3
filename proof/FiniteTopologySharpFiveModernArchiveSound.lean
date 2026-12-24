module

public import FiniteTopologySharpFiveModernArchive
public import FiniteTopologyModernRefinedMarkedDegree
public import FiniteTopologyPinnedDownUp
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace FiniteTopology.SharpFiveModern

open MarkedOrder.ThirteenShallowEightRegrowthModern

theorem entry_source_eq (e : Entry) :
    e.source = appendDownUp 12 e.survivor ⟨e.below, e.above⟩ := rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked_source_orders : (sourceRepresentatives.all (orderCheck 13)) = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked_target_orders : (targetRepresentatives.all (orderCheck 12)) = true :=
  by decide +kernel

theorem sourceOrder {r : Rows} (h : r ∈ sourceRepresentatives) : StrictOrder 13 r :=
  orderCheck_sound (List.all_eq_true.mp checked_source_orders r h)

theorem targetOrder {r : Rows} (h : r ∈ targetRepresentatives) : StrictOrder 12 r :=
  orderCheck_sound (List.all_eq_true.mp checked_target_orders r h)

theorem archive_maps_to_representatives {entry : Entry} (listed : entry ∈ archive)
    (actual : StrictOrder 13 entry.source) :
    ∃ r ∈ sourceRepresentatives, ∃ target ∈ targetRepresentatives,
      target = entry.survivor ∧ ∃ order : StrictOrder 13 r,
        ∃ e : CategoryOrder order ≃o CategoryOrder actual, e (Fin.last 12) = Fin.last 12 := by
  have checked := List.all_eq_true.mp archive_checked entry listed
  unfold verifiedEntry at checked
  cases source : sourceRepresentatives[entry.sourceClass]? with
  | none => simp [source] at checked
  | some r =>
    cases target : targetRepresentatives[entry.targetClass]? with
    | none => simp [source, target] at checked
    | some s =>
      have parts : ((s == entry.survivor) && markedArithmeticCheck 12 r entry.source entry.labels) = true := by
        simpa only [source, target] using checked
      obtain ⟨same, arithmetic⟩ := Bool.and_eq_true_iff.mp parts
      have listedR := List.mem_of_getElem? source
      let order := sourceOrder listedR
      obtain ⟨fixed, inj, compares⟩ := markedArithmeticCheck_sound arithmetic
      let f := pointOf entry.labels
      have injective : Function.Injective f := fun _ _ => inj _ _
      let e := Equiv.ofBijective f ⟨injective, Finite.surjective_of_injective injective⟩
      have markedIso := (markedIsoCheck_iff order actual).mpr ⟨e, fixed, compares⟩
      obtain ⟨transport, pinned⟩ := (markedIsoCheck_iff_orderIso order actual).mp markedIso
      exact ⟨r, listedR, s, List.mem_of_getElem? target, beq_iff_eq.mp same, order, transport, pinned⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem source_keys_verified :
    sourceRepresentatives.map (fun r => markedDegreeFingerprint r (Fin.last 12)) = sourceKeys :=
  by decide +kernel

set_option maxRecDepth 30000 in
theorem source_keys_nodup : sourceKeys.Nodup := by decide

theorem pairwise_marked_source_classes {r s : Rows}
    (hl : r ∈ sourceRepresentatives) (hr : s ∈ sourceRepresentatives) (different : r ≠ s) :
    ¬ ∃ e : CategoryOrder (sourceOrder hl) ≃o CategoryOrder (sourceOrder hr),
      e (Fin.last 12) = Fin.last 12 := by
  rintro ⟨e, fixed⟩
  have distinct : (sourceRepresentatives.map (fun r => markedDegreeFingerprint r (Fin.last 12))).Nodup :=
    source_keys_verified.symm ▸ source_keys_nodup
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ distinct)).mp distinct
  exact different (inj r hl s hr (markedDegreeFingerprint_eq_of_iso (sourceOrder hl) (sourceOrder hr) e fixed))

#print axioms entry_source_eq
#print axioms checked_source_orders
#print axioms checked_target_orders
#print axioms archive_maps_to_representatives
#print axioms pairwise_marked_source_classes

end FiniteTopology.SharpFiveModern
