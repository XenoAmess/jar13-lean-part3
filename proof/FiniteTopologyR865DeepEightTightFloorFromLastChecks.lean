module

public import FiniteTopologyR865DeepEightClosedIntermediateStrictDrop
public import FiniteTopologyDeepEightPrincipalInsertionAudit
import all FiniteTopologyDeepEightFastInsertionAudit
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen WeakDeletionMaskedBeat Topology
open private FiniteTopology.DeepEightCatalogue.checkedNeighborhood_eq
  from FiniteTopologyDeepEightFastInsertionAudit

private theorem weak_mask_of_profile {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    {b j : Nat} (profile : HasAtlasProfile (ofRows order mark) 8 2 b j) :
    maskedWeak (upperMasks 13 r) (lowerMasks 13 r) mark = true := by
  classical
  let _ : Fintype (ofRows order mark).Point := inferInstanceAs (Fintype (Fin 13))
  obtain ⟨_, _, _, endpoints⟩ := profile
  obtain ⟨weak, _, _⟩ := endpoints.holds
  exact (maskedWeak_iff order mark).mpr
    ((greedyWeakCheck_iff order List.nodup_range (fun _ hi => List.mem_range.mp hi) mark).mpr
      ((weakWithin_iff_isWeakPoint order mark).mpr weak))

theorem FastLastInsertionGroup.floor_of_checked_candidate {group : FastLastInsertionGroup}
    {d : DownUpDescriptor}
    (tested : group.checkCandidate (group.old.filter (fun w => w.holds group.original.base 11)) d = true)
    (indices : ∀ hit ∈ group.original.witnesses, hit.index < twoBeatCases.length)
    (origin : StrictOrder 13 (appendDownUp 12 group.original.base d))
    {b j : Nat} (lower : b < 8) (profile : HasAtlasProfile (ofRows origin 11) 8 2 b j)
    (floor : ∀ entry ∈ twoBeatCases, ∀ target : StrictOrder 13 entry.rows,
      HasAtlasProfile (ofRows target 12) 8 2 b j → 5 ≤ b) :
    5 ≤ b := by
  let _ : Finite (ofRows origin 11).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows origin 11).Point = 13 := Nat.card_fin _
  have rigid := DeepEightStrictDrop.marked_irreducible_at_any_strict_drop (ofRows origin 11)
    size lower profile
  have nonBeat := mark_not_beat_at_strict_drop (ofRows origin 11) lower profile
  rcases Bool.or_eq_true_iff.mp tested with earlier | usual
  · rcases Bool.or_eq_true_iff.mp earlier with old | weak
    · obtain ⟨witness, inOld, notRemoved⟩ := List.any_eq_true.mp old
      have already := (List.mem_filter.mp inOld).2
      exact (witness.rejectsIrreducible already notRemoved origin nonBeat rigid).elim
    · unfold FastLastInsertionGroup.fastReject at weak
      rw [checkedNeighborhood_eq _ origin, checkedNeighborhood_eq _ origin,
        appendedUpperMask_eq, appendedLowerMask_eq] at weak
      change (!(maskedWeak (upperMasks 13 _) (lowerMasks 13 _) (11 : Fin 13))) = true at weak
      simp [weak_mask_of_profile origin 11 profile] at weak
  unfold checkLastInsertion at usual
  split at usual
  next =>
    rcases Bool.or_eq_true_iff.mp usual with emits | hidden
    · obtain ⟨data, _, wrong⟩ := List.any_eq_true.mp emits
      exact (data.rejectsIrreducible origin 11 wrong nonBeat rigid).elim
    · simp [weak_mask_of_profile origin 11 profile] at hidden
  next hit found =>
    split at usual
    next => simp at usual
    next entry member =>
      obtain ⟨target, label, pin⟩ := MarkedRelabel.correct_sound (of_decide_eq_true usual) origin
      let _ : Finite (ofRows target 12).Point := inferInstanceAs (Finite (Fin 13))
      have transported := HasAtlasProfile.of_orderIso (M := ofRows origin 11) (N := ofRows target 12) label pin profile
      have short := indices hit (List.mem_of_find?_eq_some found)
      rw [checkedCases, List.getElem?_append_left short] at member
      exact floor entry (List.mem_of_getElem? member) target transported

theorem PrincipalInsertionGroup.floor_of_checked {group : PrincipalInsertionGroup}
    (checked : group.check = true)
    (indices : ∀ hit ∈ group.source.original.witnesses, hit.index < twoBeatCases.length)
    {d : DownUpDescriptor}
    (listed : d ∈ beatInsertionDescriptorsAt 12 group.source.original.base 11)
    (origin : StrictOrder 13 (appendDownUp 12 group.source.original.base d))
    {b j : Nat} (lower : b < 8) (profile : HasAtlasProfile (ofRows origin 11) 8 2 b j)
    (floor : ∀ entry ∈ twoBeatCases, ∀ target : StrictOrder 13 entry.rows,
      HasAtlasProfile (ofRows target 12) 8 2 b j → 5 ≤ b) :
    5 ≤ b := by
  let _ : Finite (ofRows origin 11).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows origin 11).Point = 13 := Nat.card_fin _
  have rigid := DeepEightStrictDrop.marked_irreducible_at_any_strict_drop (ofRows origin 11)
    size lower profile
  have nonBeat := mark_not_beat_at_strict_drop (ofRows origin 11) lower profile
  obtain ⟨checkLower, checkUpper⟩ := Bool.and_eq_true_iff.mp checked
  rcases at_mark_in_a_principal_branch listed with left | right
  · unfold PrincipalInsertionGroup.checkLower at checkLower
    split at checkLower
    next claim _ => exact (claim.rejectsIrreduciblePrincipalLower checkLower left origin nonBeat rigid).elim
    next =>
      exact FastLastInsertionGroup.floor_of_checked_candidate (List.all_eq_true.mp checkLower d left) indices origin lower profile floor
  · unfold PrincipalInsertionGroup.checkUpper at checkUpper
    split at checkUpper
    next claim _ => exact (claim.rejectsIrreduciblePrincipalUpper checkUpper right origin nonBeat rigid).elim
    next =>
      exact FastLastInsertionGroup.floor_of_checked_candidate (List.all_eq_true.mp checkUpper d right) indices origin lower profile floor

#print axioms FastLastInsertionGroup.floor_of_checked_candidate
#print axioms PrincipalInsertionGroup.floor_of_checked

end FiniteTopology.DeepEightCatalogue
