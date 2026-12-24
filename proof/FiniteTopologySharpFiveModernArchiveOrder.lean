module

public import FiniteTopologySharpFiveModernArchiveSound

public section

namespace FiniteTopology.SharpFiveModern

open MarkedOrder.ThirteenShallowEightRegrowthModern

private theorem orderOfPermutation {r s : Rows} (order : StrictOrder 13 r)
    {labels : List Nat} (checked : markedArithmeticCheck 12 r s labels = true) :
    StrictOrder 13 s := by
  obtain ⟨_, injective, compare⟩ := markedArithmeticCheck_sound checked
  let f := pointOf labels
  have inj : Function.Injective f := fun _ _ h => injective _ _ h
  let e := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  have transported (u v : Fin 13) : strict s u v = strict r (e.symm u) (e.symm v) := by
    have agrees (i j : Fin 13) : strict r i j = strict s (e i) (e j) := compare i j
    simpa only [e.apply_symm_apply] using (agrees (e.symm u) (e.symm v)).symm
  constructor
  · intro i
    rw [transported i i]
    exact order.irrefl _
  · intro i j k ij jk
    rw [transported i j] at ij
    rw [transported j k] at jk
    rw [transported i k]
    exact order.trans _ _ _ ij jk

theorem checked_archive_order {entry : Entry} (listed : entry ∈ archive) :
    StrictOrder 13 entry.source := by
  have result := List.all_eq_true.mp archive_checked entry listed
  unfold verifiedEntry at result
  cases source : sourceRepresentatives[entry.sourceClass]? with
  | none => simp [source] at result
  | some r =>
    cases target : targetRepresentatives[entry.targetClass]? with
    | none => simp [source, target] at result
    | some s =>
      have measured : ((s == entry.survivor) && markedArithmeticCheck 12 r entry.source entry.labels) = true := by
        simpa only [source, target] using result
      exact orderOfPermutation (sourceOrder (List.mem_of_getElem? source))
        (Bool.and_eq_true_iff.mp measured).2

/-- Every archived source and survivor has a verified representative. -/
theorem archive_covers_orders {entry : Entry} (listed : entry ∈ archive) :
    ∃ r ∈ sourceRepresentatives, ∃ target ∈ targetRepresentatives,
      target = entry.survivor ∧
        ∃ order : StrictOrder 13 r,
          ∃ e : CategoryOrder order ≃o CategoryOrder (checked_archive_order listed),
            e (Fin.last 12) = Fin.last 12 :=
  archive_maps_to_representatives listed (checked_archive_order listed)

#print axioms checked_archive_order
#print axioms archive_covers_orders

end FiniteTopology.SharpFiveModern
