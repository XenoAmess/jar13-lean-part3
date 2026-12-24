module

public import FiniteTopologyLSMarkedSingleOutsiderRosters

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualOneOutsider

/-- A down beat within the strict upper link can disappear from the ambient marked order
only if the sole outsider lies below its subject and outside its greatest predecessor. -/
theorem singleton_outsider_breaks_upper_downbeat {P : Type*} [PartialOrder P]
    {m z : P}
    (irred : NoSameColorBeat (fun x : P => x = m))
    (unique : ∀ x : P, ¬ x ≤ m → ¬ m ≤ x → x = z)
    {u v : {x : P // m < x}}
    (below : v < u) (greatest : ∀ x : {x : P // m < x}, x < u → x ≤ v) :
    z < u.val ∧ ¬ z ≤ v.val := by
  have forbidden (safe : ¬ z < u.val ∨ z ≤ v.val) : False := by
    apply (noSameColorBeat_mark_iff m).mp irred u.val v.val u.property.ne.symm v.property.ne.symm
    apply Or.inr
    refine ⟨below,?_⟩
    intro x less
    by_cases low : x ≤ m
    · exact low.trans v.property.le
    by_cases high : m ≤ x
    · exact greatest ⟨x,lt_of_le_not_ge high low⟩ less
    have only := unique x low high
    subst x
    exact safe.elim (fun failure => (failure less).elim) id
  exact ⟨not_not.mp (fun no => forbidden (Or.inl no)),fun le => forbidden (Or.inr le)⟩

/-- The required outsider downsets for distinct strict-upper-link beat witnesses are
incompatible if the subject of one lies below the predecessor of another. -/
theorem singleton_outsider_upper_downbeats_separated {P : Type*} [PartialOrder P]
    {m z : P}
    (irred : NoSameColorBeat (fun x : P => x = m))
    (unique : ∀ x : P, ¬ x ≤ m → ¬ m ≤ x → x = z)
    {u v s t : {x : P // m < x}}
    (vu : v < u) (vMax : ∀ x : {x : P // m < x}, x < u → x ≤ v)
    (ts : t < s) (tMax : ∀ x : {x : P // m < x}, x < s → x ≤ t) : ¬ s ≤ v := by
  obtain ⟨_,missing⟩ := singleton_outsider_breaks_upper_downbeat irred unique vu vMax
  obtain ⟨hit,_⟩ := singleton_outsider_breaks_upper_downbeat irred unique ts tMax
  exact fun impossible => missing (hit.le.trans impossible)

theorem no_nested_downbeat_in_single_outsider_upper_link
    (M : MarkedOrder.{0}) [Finite M.Point]
    (irred : NoSameColorBeat (fun x : M.Point => x = M.mark))
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1)
    {u v : {x : M.Point // M.mark < x}}
    (vu : v < u) (vMax : ∀ x : {x : M.Point // M.mark < x}, x < u → x ≤ v) :
    ¬ DownBeat v := by
  obtain ⟨z,only⟩ := Nat.card_eq_one_iff_exists.mp one
  have unique (x : M.Point) (lo : ¬ x ≤ M.mark) (hi : ¬ M.mark ≤ x) : x = z.val :=
    congrArg Subtype.val (only ⟨x,lo,hi⟩)
  rintro ⟨t,tv,tMax⟩
  exact singleton_outsider_upper_downbeats_separated irred unique vu vMax tv tMax le_rfl

#print axioms singleton_outsider_breaks_upper_downbeat
#print axioms singleton_outsider_upper_downbeats_separated
#print axioms no_nested_downbeat_in_single_outsider_upper_link

end FiniteTopology.MarkedOrder.ThirteenOneSide