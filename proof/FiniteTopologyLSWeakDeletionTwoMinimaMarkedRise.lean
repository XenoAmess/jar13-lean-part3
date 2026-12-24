module

public import FiniteTopologyLSWeakDeletionSharpPinnedRise
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologySmallLSComponents

@[expose] public section

/-! The marked vertex in a strict ordinary rise to a two-minimum core. -/
namespace FiniteTopology

open ObstructionStructure Topology

local instance {X : Type*} [PartialOrder X] : PartialOrder (WithUpperSet X) :=
  inferInstanceAs (PartialOrder X)

universe u

set_option linter.unusedVariables false in
/-- In any strict ordinary rise to a beat-free survivor with exactly two minima,
the marked weak point lies strictly above both minima. -/
theorem target_minimum_lt_mark_of_ordinary_weakDeletion_rise
    {P : Type u} [PartialOrder P] {x : P} (weak : IsWeakPoint x)
    [Fintype {p : P // p ≠ x}] (core : NoBeat {p : P // p ≠ x})
    (count : (minima {p : P // p ≠ x}).card = 2) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {p : P // p ≠ x}) b) (rise : a < b)
    (p : {y : P // y ≠ x}) (pm : IsMin p) : p.val < x := by
  classical
  let Q := {p : P // p ≠ x}
  change (minima Q).card = 2 at count
  obtain ⟨p', p'm, q', q'm, hne⟩ :=
    Finset.one_lt_card.mp (show 1 < (minima Q).card by omega)
  obtain ⟨q, qm, apart⟩ : ∃ q : Q, IsMin q ∧ p ≠ q := by
    by_cases eq : p = p'
    · exact ⟨q', mem_minima.mp q'm, eq.symm ▸ hne⟩
    · exact ⟨p', mem_minima.mp p'm, eq⟩
  have classify (r : Q) (rm : IsMin r) : r = p ∨ r = q := by
    apply Classical.byContradiction
    intro other
    have large := card_three_of_mem_distinct (mem_minima.mpr pm) (mem_minima.mpr qm)
      (mem_minima.mpr rm) apart (fun eq => other (Or.inl eq.symm)) (fun eq => other (Or.inr eq.symm))
    have three : 3 ≤ (minima Q).card := large
    rw [count] at three
    omega

  have below_p {r : Q} (rm : ¬ IsMin r) : p.val < r.val :=
    every_minimum_below_of_two_minima core count.le pm rm
  have below_q {r : Q} (rm : ¬ IsMin r) : q.val < r.val :=
    every_minimum_below_of_two_minima core count.le qm rm
  apply Classical.byContradiction
  intro bad
  have only_q (r : P) (rx : r < x) : r = q.val := by
    let s : Q := ⟨r,rx.ne⟩
    have sm : IsMin s := by
      apply Classical.byContradiction
      intro nonmin
      exact bad ((below_p nonmin).trans rx)
    rcases classify s sm with eq | eq
    · exact (bad (show p.val < x from (congrArg Subtype.val eq) ▸ rx)).elim
    · exact congrArg Subtype.val eq
  by_cases qx : q.val < x
  · exact no_common_anchor_of_ordinary_weakDeletion_rise before after rise q
      ⟨fun r rx => (only_q r rx).le, fun r xr => qx.le.trans xr.le⟩
  · have no_lower (r : P) : ¬ r < x := fun rx =>
      qx (show q.val < x from (only_q r rx) ▸ rx)
    by_cases xp : x < p.val
    · by_cases xq : x < q.val
      · have allAbove (r : Q) : x < r.val := by
          by_cases rm : IsMin r
          · rcases classify r rm with eq | eq
            · exact (congrArg Subtype.val eq).symm ▸ xp
            · exact (congrArg Subtype.val eq).symm ▸ xq
          · exact xp.trans (below_p rm)
        rcases weak with lower | upper
        · letI := lower
          obtain ⟨y⟩ := (inferInstance : Nonempty (WithUpperSet {v : P // v < x}))
          exact no_lower _ (WithUpperSet.ofUpperSet y).property
        · let e : {v : P // x < v} ≃o Q :=
            ⟨⟨fun v => ⟨v.val,v.property.ne.symm⟩, fun v => ⟨v.val,allAbove v⟩,
              fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩, fun {_ _} => Iff.rfl⟩
          have hc : ContractibleSpace (WithUpperSet Q) :=
            (upperSetHomeomorph e).contractibleSpace_iff.mp upper

          letI : Nontrivial (WithUpperSet Q) :=
            ⟨⟨WithUpperSet.toUpperSet p,WithUpperSet.toUpperSet q,
              fun e => apart (congrArg WithUpperSet.ofUpperSet e)⟩⟩
          letI : Finite (WithUpperSet Q) := inferInstanceAs (Finite Q)
          have hcore : NoBeat (WithUpperSet Q) := fun y => core (WithUpperSet.ofUpperSet y)
          exact not_contractible_of_noBeat hcore hc
      · have anchor (r : P) (xr : x < r) : p.val ≤ r := by
          let z : Q := ⟨r,xr.ne.symm⟩
          by_cases zm : IsMin z
          · rcases classify z zm with eq | eq
            · exact (congrArg Subtype.val eq).symm.le
            · exact (xq ((congrArg Subtype.val eq) ▸ xr)).elim
          · exact (below_p zm).le
        exact no_common_anchor_of_ordinary_weakDeletion_rise before after rise p
          ⟨fun r rx => (no_lower r rx).elim, anchor⟩
    · have anchor (r : P) (xr : x < r) : q.val ≤ r := by
        let z : Q := ⟨r,xr.ne.symm⟩
        by_cases zm : IsMin z
        · rcases classify z zm with eq | eq
          · exact (xp ((congrArg Subtype.val eq) ▸ xr)).elim
          · exact (congrArg Subtype.val eq).symm.le
        · exact (below_q zm).le
      exact no_common_anchor_of_ordinary_weakDeletion_rise before after rise q
        ⟨fun r rx => (no_lower r rx).elim, anchor⟩

#print axioms target_minimum_lt_mark_of_ordinary_weakDeletion_rise

end FiniteTopology
