module

public import Mathlib.Data.Fintype.Sets
public import FiniteTopologySharpFiveModernProfileInputComplete
public import FiniteTopologySharpFiveModernSourceQuotient
public import FiniteTopologyLSWeakDeletionThirteenSharpRisePairedProfiles

public section

namespace FiniteTopology.SharpFiveModern

open MarkedOrder SharpRiseOrdinaryArchiveB5

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) (point : CategoryOrder order) :
    DecidableEq {q : CategoryOrder order // q ≠ point} :=
  inferInstanceAs (DecidableEq {q : Fin n // q ≠ point})

theorem archive_has_actual_profile {entry : Entry} (listed : entry ∈ archive) :
    HasAtlasProfile (ofRows (checked_archive_order listed) (Fin.last 12)) 4 1 5 1 := by
  letI : Fintype (ofRows (checked_archive_order listed) (Fin.last 12)).Point := inferInstanceAs (Fintype (Fin 13))
  letI : DecidableEq (ofRows (checked_archive_order listed) (Fin.last 12)).Point := inferInstanceAs (DecidableEq (Fin 13))
  letI : Finite (ofRows (checked_archive_order listed) (Fin.last 12)).Point := inferInstanceAs (Finite (Fin 13))
  have input := archive_profile_inputs listed
  obtain ⟨source, weak, _, before, after⟩ :=
    actual_full_profiles_of_mem (entry.survivorOrder (checked_archive_order listed)) input.1
  refine ⟨by decide, inferInstance,
    orderComponentCount_one_of_rowConnectivityCheck (checked_archive_order listed) input.2, ?_⟩
  exact ⟨inferInstance, inferInstance, weak, before, after⟩

theorem represented_sharp_five_profile {M : MarkedOrder.{0}} (known : FromArchive M) :
    Nat.card M.Point = 13 ∧ HasAtlasProfile M 4 1 5 1 := by
  obtain ⟨entry, listed, ⟨labels, mark⟩⟩ := known
  letI : Finite (ofRows (checked_archive_order listed) (Fin.last 12)).Point := inferInstanceAs (Finite (Fin 13))
  letI : Finite M.Point := Finite.of_injective labels.symm labels.symm.injective
  have size : Nat.card (ofRows (checked_archive_order listed) (Fin.last 12)).Point = 13 := by
    change Nat.card (Fin 13) = 13
    simp
  exact ⟨(Nat.card_congr labels.toEquiv.symm).trans size,
    (archive_has_actual_profile listed).of_orderIso labels mark⟩

theorem verified_distinct_sharp_five_sources :
    ∃ source : Fin 211 → MarkedOrder.{0},
      (∀ i, Nat.card (source i).Point = 13 ∧ HasAtlasProfile (source i) 4 1 5 1) ∧
      (∀ i j, MarkedIsomorphic (source i) (source j) → i = j) := by
  let len : Fin 211 ≃ Fin sourceRepresentatives.length := finCongr archive_counts.2.1.symm
  let source : Fin 211 → MarkedOrder.{0} := fun i => (sourceCatalogue.entry (len i)).1
  exact ⟨source, fun i => represented_sharp_five_profile (sourceCatalogue.entry (len i)).2,
    fun i j iso => len.injective (sourceCatalogue.distinct (len i) (len j) iso)⟩

#print axioms archive_has_actual_profile
#print axioms represented_sharp_five_profile
#print axioms verified_distinct_sharp_five_sources

end FiniteTopology.SharpFiveModern