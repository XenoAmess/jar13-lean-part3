module

public import FiniteTopologyLSMarkedAtlasStepSound
public import FiniteTopologyLSMarkedPairDecision13
public import FiniteTopologyLSMarkedCanonicalCoverage

@[expose] public section


namespace FiniteTopology.MarkedOrder

open Topology

/-- Test the exact profile on the unique representative whose mark is last. -/
def canonicalAtlasCheck (n : Nat) (row : Rows) (a i b j : Nat) : Bool :=
  (markedCanonicalRows row (Fin.last n) (Fin.last n) == row) &&
    markedPairCheck n row a i b j

private def AtlasMatch (M : MarkedOrder.{0}) (n a i b j : Nat) (row : Rows) : Prop :=
  canonicalAtlasCheck n row a i b j = true ∧
    ∃ order : StrictOrder (n+1) row, ∃ iso : CategoryOrder order ≃o M.Point,
      iso (Fin.last n) = M.mark

private theorem AtlasMatch.unique {M : MarkedOrder.{0}} {n a i b j : Nat} {left right : Rows}
    (l : AtlasMatch M n a i b j left) (r : AtlasMatch M n a i b j right) :
    left = right := by
  obtain ⟨lcheck,lo,li,lm⟩ := l
  obtain ⟨rcheck,ro,ri,rm⟩ := r
  have lkey := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lcheck).1
  have rkey := beq_iff_eq.mp (Bool.and_eq_true_iff.mp rcheck).1
  let transfer := li.trans ri.symm
  have sent : transfer (Fin.last n) = Fin.last n := by
    change ri.symm (li (Fin.last n)) = Fin.last n
    rw [lm, ← rm]
    exact ri.symm_apply_apply (show CategoryOrder ro from Fin.last n)
  have keys := (markedCanonicalRows_eq_iff lo ro (Fin.last n) (Fin.last n) (Fin.last n)).mpr
    ⟨transfer,sent⟩
  exact lkey.symm.trans (keys.trans rkey)

/-- A finite marked source has the specified genuine weak-two profile exactly
when it has one canonical accepted row at its size. -/
theorem canonicalAtlas_exact (M : MarkedOrder.{0}) [Finite M.Point] {n cap : Nat}
    (criterion : BinaryOrderCriterion cap) (size : Nat.card M.Point = n+1)
    (positive : 0 < n) (small : n+1 ≤ cap) (a i b j : Nat) :
    HasAtlasProfile M a i b j ↔
      ∃! row, canonicalAtlasCheck n row a i b j = true ∧
        ∃ order : StrictOrder (n+1) row, ∃ iso : CategoryOrder order ≃o M.Point,
          iso (Fin.last n) = M.mark := by
  change HasAtlasProfile M a i b j ↔ ∃! row, AtlasMatch M n a i b j row
  constructor
  · intro actual
    obtain ⟨row,order,key,iso,marked⟩ := exists_canonical_marked_rows M size
    let N := ofRows order (Fin.last n)
    letI : Finite N.Point := inferInstanceAs (Finite (Fin (n+1)))
    have prof : HasAtlasProfile N a i b j :=
      HasAtlasProfile.of_markedIso iso.symm (iso.symm_apply_eq.mpr marked.symm) actual
    have verified := (markedPairCheck_iff criterion order positive small a i b j).mpr prof
    have witness : AtlasMatch M n a i b j row :=
      ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr key,verified⟩,order,iso,marked⟩
    exact ⟨row,witness,fun _ another => AtlasMatch.unique another witness⟩
  · rintro ⟨row,⟨verified,order,iso,marked⟩,_⟩
    let N := ofRows order (Fin.last n)
    letI : Finite N.Point := inferInstanceAs (Finite (Fin (n+1)))
    have prof := (markedPairCheck_iff criterion order positive small a i b j).mp
      (Bool.and_eq_true_iff.mp verified).2
    exact HasAtlasProfile.of_markedIso iso marked prof

#print axioms canonicalAtlas_exact

end FiniteTopology.MarkedOrder