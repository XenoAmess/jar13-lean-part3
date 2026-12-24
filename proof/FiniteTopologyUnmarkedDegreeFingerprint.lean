module

public import FiniteTopologyModernRefinedMarkedDegree
public import FiniteTopologyPinnedDownUp
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace FiniteTopology

/-- Use a fresh isolated point as the distinguished label to obtain an unmarked invariant. -/
def unmarkedDegreeFingerprint (n : Nat) (rows : Rows) : Nat :=
  markedDegreeFingerprint (appendDownUp n rows ⟨0,0⟩) (Fin.last n)

theorem unmarkedDegreeFingerprint_eq_of_iso {n : Nat} {r s : Rows}
    (left : StrictOrder n r) (right : StrictOrder n s)
    (e : CategoryOrder left ≃o CategoryOrder right) :
    unmarkedDegreeFingerprint n r = unmarkedDegreeFingerprint n s := by
  obtain ⟨rename, agrees⟩ := (isomorphic_iff_orderIso left right).mpr ⟨e⟩
  let cod := finSuccEquiv' (Fin.last n)
  let lift : Equiv.Perm (Fin (n+1)) := cod.trans ((Equiv.optionCongr rename).trans cod.symm)
  have fixed : lift (Fin.last n) = Fin.last n := by
    simp [lift, cod, Equiv.optionCongr]
  have moved (i : Fin n) : lift i.castSucc = (rename i).castSucc := by
    simp [lift, cod, Equiv.optionCongr, finSuccEquiv'_below i.castSucc_lt_last]
  have aligned (i j : Fin (n+1)) :
      strict (appendDownUp n r ⟨0,0⟩) i j =
        strict (appendDownUp n s ⟨0,0⟩) (lift i) (lift j) := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [fixed, moved, appendDownUp_old_old, appendDownUp_last_last,
        appendDownUp_last_old, appendDownUp_old_last, Nat.zero_testBit, agrees]
  have profile := refinedMarkedDegreeProfile_perm (e := lift) fixed aligned
  unfold unmarkedDegreeFingerprint markedDegreeFingerprint
  rw [(profile.map _).sum_eq]

#print axioms unmarkedDegreeFingerprint_eq_of_iso

end FiniteTopology
