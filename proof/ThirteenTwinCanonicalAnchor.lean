module

public import ThirteenBeatAnchorPreparedRoutes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology
open scoped BigOperators

def incidencePriority (d : DownUpDescriptor) (x : Fin 12) : Nat :=
  if d.below.testBit x then 2 else if d.above.testBit x then 1 else 0

def sameStrictNeighbours (r : Rows) (a b : Fin 12) : Prop :=
  (∀ x : Fin 12, strict r a x = strict r b x) ∧
  ∀ x : Fin 12, strict r x a = strict r x b

def orderedTwinAttachments (r : Rows) (mark : Fin 12) (d : DownUpDescriptor) : Prop :=
  ∀ a b : Fin 12, a < b → a ≠ mark → b ≠ mark → sameStrictNeighbours r a b →
    incidencePriority d b ≤ incidencePriority d a

def attachmentWeight (d : DownUpDescriptor) : Nat :=
  ∑ p : Fin 12, incidencePriority d p * p.val

private theorem score_less {p q x y : Nat} (point : p < q) (colour : x < y) :
    y * p + x * q < x * p + y * q := by
  obtain ⟨step,heq⟩ := Nat.exists_eq_add_of_le point.le
  obtain ⟨amount,keq⟩ := Nat.exists_eq_add_of_le colour.le
  have pos : 0 < amount * step := Nat.mul_pos (by omega) (by omega)
  rw [heq,keq]
  simp only [Nat.add_mul,Nat.mul_add]
  omega

private theorem swap_weight_lower {a b : Fin 12} {d next : DownUpDescriptor}
    (ordered : a < b) (bad : incidencePriority d a < incidencePriority d b)
    (changed : ∀ i : Fin 12, incidencePriority next i = incidencePriority d (Equiv.swap a b i)) :
    attachmentWeight next < attachmentWeight d := by
  have distinct := ordered.ne
  let others := (Finset.univ.erase a).erase b
  let f (z : Fin 12) := incidencePriority d z * z.val
  let g (z : Fin 12) := incidencePriority next z * z.val
  have aIn : a ∈ (Finset.univ : Finset (Fin 12)) := Finset.mem_univ _
  have bIn : b ∈ (Finset.univ.erase a : Finset (Fin 12)) := Finset.mem_erase.mpr ⟨distinct.symm,Finset.mem_univ _⟩
  have totals (h : Fin 12 → Nat) :
      (∑ z, h z) = (∑ z ∈ others, h z) + h b + h a := by
    rw [Finset.sum_erase_add _ h bIn,Finset.sum_erase_add _ h aIn]
  have equal : (∑ z ∈ others, g z) = ∑ z ∈ others, f z := by
    apply Finset.sum_congr rfl
    intro z inOther
    have located : z ≠ b ∧ z ≠ a ∧ z ∈ (Finset.univ : Finset (Fin 12)) := by
      simpa [others,Finset.mem_erase] using inOther
    obtain ⟨hb,ha,_⟩ := located
    dsimp only [g,f]
    rw [changed,Equiv.swap_apply_of_ne_of_ne ha hb]
  change (∑ z, g z) < ∑ z, f z
  rw [totals g, totals f, equal]
  dsimp only [g,f]
  rw [changed a,changed b,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have strictWeight := score_less (show a.val < b.val from ordered) bad
  omega

noncomputable def twinSwap {r : Rows} (ord : StrictOrder 12 r) {a b : Fin 12}
    (same : sameStrictNeighbours r a b) : CategoryOrder ord ≃o CategoryOrder ord := by
  classical
  let e := Equiv.swap a b
  have left (i j : Fin 12) : strict r (e i) j = strict r i j := by
    by_cases h : i = a
    · subst i
      simpa only [e,Equiv.swap_apply_left] using (same.1 j).symm
    · by_cases j' : i = b
      · subst i
        simpa only [e,Equiv.swap_apply_right] using same.1 j
      · simp only [e,Equiv.swap_apply_of_ne_of_ne h j']
  have right (i j : Fin 12) : strict r i (e j) = strict r i j := by
    by_cases h : j = a
    · subst j
      simpa only [e,Equiv.swap_apply_left] using (same.2 i).symm
    · by_cases h' : j = b
      · subst j
        simpa only [e,Equiv.swap_apply_right] using same.2 i
      · simp only [e,Equiv.swap_apply_of_ne_of_ne h h']
  refine ⟨e,?_⟩
  intro (x : Fin 12) (y : Fin 12)
  change (e x = e y ∨ strict r (e x) (e y) = true) ↔ (x = y ∨ strict r x y = true)
  rw [e.apply_eq_iff_eq,left,right]

theorem exists_pinned_with_ordered_twins {P : Type*} [PartialOrder P] {x : P} {r : Rows}
    (ord : StrictOrder 12 r) (mark : Fin 12) (base : CategoryOrder ord ≃o {z : P // z ≠ x}) :
    ∃ choice : CategoryOrder ord ≃o {z : P // z ≠ x},
      choice (show CategoryOrder ord from mark) = base (show CategoryOrder ord from mark) ∧
      orderedTwinAttachments r mark (encodePinnedDownUp ord x choice).descriptor := by
  classical
  let Candidates (rank : Nat) : Prop :=
    ∃ e : CategoryOrder ord ≃o {z : P // z ≠ x},
      e (show CategoryOrder ord from mark) = base (show CategoryOrder ord from mark) ∧
      attachmentWeight (encodePinnedDownUp ord x e).descriptor = rank
  have existsCandidate : ∃ rank, Candidates rank :=
    ⟨_,base,rfl,rfl⟩
  obtain ⟨choice,pinned,rankEq⟩ := Nat.find_spec existsCandidate
  refine ⟨choice,pinned,?_⟩
  intro a b ordered awayA awayB same
  by_contra! inverted
  let swap := twinSwap ord same
  let alternative := swap.trans choice
  have sameMark : alternative (show CategoryOrder ord from mark) =
      base (show CategoryOrder ord from mark) := by
    change choice (show CategoryOrder ord from Equiv.swap a b mark) = base (show CategoryOrder ord from mark)
    simpa only [Equiv.swap_apply_of_ne_of_ne awayA.symm awayB.symm] using pinned
  let orig := encodePinnedDownUp ord x choice
  let next := encodePinnedDownUp ord x alternative
  have oldState (i : Fin 12) :
      incidencePriority next.descriptor i = incidencePriority orig.descriptor (Equiv.swap a b i) := by
    unfold incidencePriority
    have low : next.descriptor.below.testBit i = orig.descriptor.below.testBit (Equiv.swap a b i) := by
      apply Bool.eq_iff_iff.mpr
      exact (next.below_iff i).trans (orig.below_iff (Equiv.swap a b i)).symm
    have high : next.descriptor.above.testBit i = orig.descriptor.above.testBit (Equiv.swap a b i) := by
      apply Bool.eq_iff_iff.mpr
      exact (next.above_iff i).trans (orig.above_iff (Equiv.swap a b i)).symm
    rw [low,high]
  have newCandidate : Candidates (attachmentWeight next.descriptor) := ⟨alternative,sameMark,rfl⟩
  have couldNot := Nat.find_min' existsCandidate newCandidate
  have lowers := swap_weight_lower ordered inverted oldState
  change attachmentWeight orig.descriptor = Nat.find existsCandidate at rankEq
  apply not_lt_of_ge couldNot
  rw [← rankEq]
  exact lowers

#print axioms exists_pinned_with_ordered_twins

end ThirteenNoBeatLayout.OneBeatCore