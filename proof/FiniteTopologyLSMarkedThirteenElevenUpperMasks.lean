module

public import FiniteTopologyLSMarkedThirteenElevenUpperAttachment

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualOneOutsider

theorem eleven_upper_ideal_blocks_required_beats {r : Rows} (R : StrictOrder 11 r) {up : Nat}
    (source : StrictOrder 13 (rows 0 11 [] r 0 up))
    (irred : NoSameColorBeat
      (fun q : CategoryOrder source => q = ThirteenDualOneOutsider.mark 0 11))
    {u v : CategoryOrder R} (uv : u < v) (least : ∀ q : CategoryOrder R, u < q → v ≤ q) :
    up.testBit (show Fin 11 from u).val = true ∧ up.testBit (show Fin 11 from v).val = false := by
  let P := CategoryOrder source
  let m : P := ThirteenDualOneOutsider.mark 0 11
  let out : P := place 0 11 (.inr 0)
  let between (x : CategoryOrder R) : P := place 0 11 (.inl (.inr x))
  have ascend (x : CategoryOrder R) : m < between x := by
    change strict (rows 0 11 [] r 0 up) (show Fin 13 from m) (show Fin 13 from between x) = true
    rw [strict_rows]
    simp only [m,ThirteenDualOneOutsider.mark,between,Equiv.symm_apply_apply,relation]
  have constrains (x y : CategoryOrder R) : between x < between y ↔ y < x := by
    change strict (rows 0 11 [] r 0 up) (show Fin 13 from between x) (show Fin 13 from between y) = true ↔
        strict r (show Fin 11 from y) (show Fin 11 from x) = true
    rw [strict_rows]
    simp only [between,Equiv.symm_apply_apply,relation]
  have aboveOut (x : CategoryOrder R) : out < between x ↔ up.testBit (show Fin 11 from x).val = true := by
    change strict (rows 0 11 [] r 0 up) (show Fin 13 from out) (show Fin 13 from between x) = true ↔ _
    rw [strict_rows]
    simp only [out,between,Equiv.symm_apply_apply,relation]
  have distinct : out ≠ m := by
    intro eq
    have sides := (place 0 11).injective eq
    contradiction
  have incomparable : ¬ out ≤ m ∧ ¬ m ≤ out := by
    constructor
    · intro le
      rcases le_iff_eq_or_lt.mp le with same | edge
      · exact distinct same
      · change strict (rows 0 11 [] r 0 up) (show Fin 13 from out) (show Fin 13 from m) = true at edge
        rw [strict_rows] at edge
        simp only [out,m,ThirteenDualOneOutsider.mark,Equiv.symm_apply_apply,relation] at edge
        contradiction
    · intro le
      rcases le_iff_eq_or_lt.mp le with same | edge
      · exact distinct same.symm
      · change strict (rows 0 11 [] r 0 up) (show Fin 13 from m) (show Fin 13 from out) = true at edge
        rw [strict_rows] at edge
        simp only [out,m,ThirteenDualOneOutsider.mark,Equiv.symm_apply_apply,relation] at edge
        contradiction
  have partition (x : P) : x = m ∨ x = out ∨ ∃ q : CategoryOrder R, x = between q := by
    let cell := (place 0 11).symm (show Fin 13 from x)
    have equality : place 0 11 cell = (show Fin 13 from x) := (place 0 11).apply_symm_apply _
    rcases location : cell with (((q | q) | q) | q)
    · exact Fin.elim0 q
    · have ran : q = 0 := Subsingleton.elim _ _
      simp only [location,ran] at equality
      exact Or.inl equality.symm
    · simp only [location] at equality
      exact Or.inr (Or.inr ⟨q,equality.symm⟩)
    · have ran : q = 0 := Subsingleton.elim _ _
      simp only [location,ran] at equality
      exact Or.inr (Or.inl equality.symm)
  let upperU : {x : P // m < x} := ⟨between u,ascend u⟩
  let upperV : {x : P // m < x} := ⟨between v,ascend v⟩
  have greatest (x : {x : P // m < x}) (less : x < upperU) : x ≤ upperV := by
    obtain atMark | atOut | ⟨q,atQ⟩ := partition x.val
    · exact False.elim (x.property.ne atMark.symm)
    · exact False.elim (incomparable.2 (atOut ▸ x.property.le))
    · change x.val < between u at less
      rw [atQ] at less
      have above : u < q := (constrains q u).mp less
      have after := least q above
      change x.val ≤ between v
      rw [atQ]
      rcases le_iff_eq_or_lt.mp after with equal | strict
      · exact le_of_eq (congrArg between equal.symm)
      · exact ((constrains q v).mpr strict).le
  have unique (x : P) (noLower : ¬ x ≤ m) (noUpper : ¬ m ≤ x) : x = out := by
    rcases partition x with equal | already | ⟨q,atQ⟩
    · exact (noLower (le_of_eq equal)).elim
    · exact already
    · exact (noUpper ((ascend q).le.trans (le_of_eq atQ.symm))).elim
  have breaks := singleton_outsider_breaks_upper_downbeat irred unique
    (u := upperU) (v := upperV) ((constrains v u).mpr uv) greatest
  exact ⟨(aboveOut u).mp breaks.1,
    Bool.eq_false_iff.mpr (fun bit => breaks.2 (((aboveOut v).mpr bit).le))⟩

#print axioms eleven_upper_ideal_blocks_required_beats

/-- The exact actual eleven-zero geometry supplies both the link hypotheses and all
required outsider-ideal bits for any subsequent finite routing proof. -/
theorem actual_eleven_upper_link_mask_geometry
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r : Rows, ∃ R : StrictOrder 11 r,
      (∀ x : CategoryOrder R, ¬ DownBeat x) ∧
      (∀ x : CategoryOrder R, ¬ ∀ y : CategoryOrder R, y ≤ x) ∧
      ContractibleSpace (WithUpperSet (CategoryOrder R)) ∧
      3 ≤ Nat.card {x : CategoryOrder R // IsMin x} ∧
      ∃ up ∈ ideals 11 r,
        (∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
          up.testBit (show Fin 11 from u).val = true ∧
          up.testBit (show Fin 11 from v).val = false) ∧
        ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
          MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  obtain ⟨r,R,noDown,noGreatest,contracts,minimumCount,up,available,order,model⟩ :=
    actual_eleven_upper_link_attachment M size actual irred empty one
  have core := model.noSameColorBeat_iff.mpr irred
  exact ⟨r,R,noDown,noGreatest,contracts,minimumCount,up,available,
    fun _ _ uv least => eleven_upper_ideal_blocks_required_beats R order core uv least,order,model⟩

#print axioms actual_eleven_upper_link_mask_geometry
/-- Every possible same-colour beat in an order with these two minima is ruled out
by the internal upper-link and outsider-link conditions. -/
theorem marked_irreducible_of_two_minimal_attachment {P : Type*} [PartialOrder P] {m z : P}
    (minZ : IsMin z) (out : ¬ m ≤ z)
    (positions : ∀ x : P, x = m ∨ x = z ∨ m < x)
    (noUpperBeat : ∀ x : {y : P // m < y}, ¬ UpBeat x)
    (noLeastAboveZ : ∀ x : {y : P // z < y}, ¬ ∀ w : {y : P // z < y}, x ≤ w)
    (blocked : ∀ u v : {y : P // m < y}, v < u →
      (∀ w : {y : P // m < y}, w < u → w ≤ v) → z < u.val ∧ ¬ z ≤ v.val) :
    NoSameColorBeat (fun x : P => x = m) := by
  apply (noSameColorBeat_mark_iff m).mpr
  intro x d notX notD beat
  rcases positions x with xMark | xOut | xAbove
  · exact notX xMark
  · subst x
    rcases beat with ⟨step,least⟩ | ⟨step,_⟩
    · exact noLeastAboveZ ⟨d,step⟩ (fun w => least w.val w.property)
    · exact (not_lt_of_ge (minZ step.le)) step
  · rcases beat with ⟨step,least⟩ | ⟨step,greatest⟩
    · let u : {y : P // m < y} := ⟨x,xAbove⟩
      let v : {y : P // m < y} := ⟨d,xAbove.trans step⟩
      exact noUpperBeat u ⟨v,step,fun w beyond => least w.val beyond⟩
    · rcases positions d with dMark | dOut | dAbove
      · exact notD dMark
      · subst d
        exact out (greatest m xAbove)
      · let u : {y : P // m < y} := ⟨x,xAbove⟩
        let v : {y : P // m < y} := ⟨d,dAbove⟩
        obtain ⟨hit,miss⟩ := blocked u v step (fun w below => greatest w.val below)
        exact miss (greatest z hit)

#print axioms marked_irreducible_of_two_minimal_attachment
end FiniteTopology.MarkedOrder.ThirteenOneSide