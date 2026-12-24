module

public import FiniteTopologyLSMarkedThirteenElevenUpperTwoTopGeometry

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ContinuousMap

private theorem contractible_of_order_retract {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (r : P →o Q) (inc : Q →o P) (fix : ∀ x, r (inc x) = x)
    (contracts : ContractibleSpace (WithUpperSet P)) : ContractibleSpace (WithUpperSet Q) := by
  letI := contracts
  have through := ((id_nullhomotopic (WithUpperSet P)).comp_left (WithUpperSet.map inc)).comp_right
    (WithUpperSet.map r)
  have same : (WithUpperSet.map r).comp ((ContinuousMap.id (WithUpperSet P)).comp (WithUpperSet.map inc)) =
      (ContinuousMap.id (WithUpperSet Q)) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg WithUpperSet.toUpperSet (fix x.ofUpperSet)
  exact (contractible_iff_id_nullhomotopic _).mpr (same ▸ through)

/-- In a contractible order with just two incomparable nonminimal points,
their common lower point is unique. Otherwise four points form a crown
which is a retract of the whole order. -/
theorem two_nonminimal_unique_shared_lower_of_contractible {P : Type*} [PartialOrder P]
    (contracts : ContractibleSpace (WithUpperSet P)) {a b c d : P}
    (notAB : ¬ a ≤ b) (notBA : ¬ b ≤ a) (maxA : IsMax a) (maxB : IsMax b)
    (nonminimal : ∀ x : P, ¬ IsMin x → x = a ∨ x = b)
    (cA : c ≤ a) (cB : c ≤ b) (dA : d ≤ a) (dB : d ≤ b) :
    c = d := by
  classical
  by_contra different
  have cNeA : c ≠ a := fun equal => notAB (equal ▸ cB)
  have cNeB : c ≠ b := fun equal => notBA (equal ▸ cA)
  have dNeA : d ≠ a := fun equal => notAB (equal ▸ dB)
  have dNeB : d ≠ b := fun equal => notBA (equal ▸ dA)
  have cBelowA := lt_of_le_of_ne cA cNeA
  have cBelowB := lt_of_le_of_ne cB cNeB
  have dBelowA := lt_of_le_of_ne dA dNeA
  have dBelowB := lt_of_le_of_ne dB dNeB
  have minC : IsMin c := by
    by_contra notMin
    exact (nonminimal c notMin).elim cNeA cNeB
  have minD : IsMin d := by
    by_contra notMin
    exact (nonminimal d notMin).elim dNeA dNeB
  let Q := {x : P // x = a ∨ x = b ∨ x = c ∨ x = d}
  let qa : Q := ⟨a,Or.inl rfl⟩
  let qb : Q := ⟨b,Or.inr (Or.inl rfl)⟩
  let qc : Q := ⟨c,Or.inr (Or.inr (Or.inl rfl))⟩
  let qd : Q := ⟨d,Or.inr (Or.inr (Or.inr rfl))⟩
  let _ : Finite Q := Finite.of_surjective
    (fun x : Fin 4 => ![qa,qb,qc,qd] x) (by
      intro x
      rcases x.property with aCase | bCase | cCase | dCase
      · exact ⟨0,Subtype.ext aCase.symm⟩
      · exact ⟨1,Subtype.ext bCase.symm⟩
      · exact ⟨2,Subtype.ext cCase.symm⟩
      · exact ⟨3,Subtype.ext dCase.symm⟩)
  let _ : Nontrivial Q := ⟨⟨qc,qd,fun eq => different (congrArg Subtype.val eq)⟩⟩
  have noLowerBeat (p : Q) (cBelow : qc < p) (dBelow : qd < p) : ¬ DownBeat p := by
    rintro ⟨x,strict,dominates⟩
    rcases x.property with atA | atB | atC | atD
    · have edge : x.val < p.val := strict
      rw [atA] at edge
      exact (not_le_of_gt edge) (maxA edge.le)
    · have edge : x.val < p.val := strict
      rw [atB] at edge
      exact (not_le_of_gt edge) (maxB edge.le)
    · have dc : d ≤ c := atC ▸ dominates qd dBelow
      exact different (le_antisymm (minC dc) dc)
    · have cd : c ≤ d := atD ▸ dominates qc cBelow
      exact different (le_antisymm cd (minD cd))
  have noUpperBeat (p : Q) (pA : p < qa) (pB : p < qb) : ¬ UpBeat p := by
    rintro ⟨x,strict,least⟩
    rcases x.property with atA | atB | atC | atD
    · exact notAB (atA ▸ least qb pB)
    · exact notBA (atB ▸ least qa pA)
    · have edge : p.val < x.val := strict
      rw [atC] at edge
      exact (not_le_of_gt edge) (minC edge.le)
    · have edge : p.val < x.val := strict
      rw [atD] at edge
      exact (not_le_of_gt edge) (minD edge.le)
  have noBeat : NoBeat Q := by
    intro x
    rcases x.property with atA | atB | atC | atD
    · have eq := Subtype.ext (show x.val = qa.val from atA)
      subst x
      exact ⟨fun ⟨_,above,_⟩ => (not_le_of_gt above) (maxA above.le),
        noLowerBeat qa cBelowA dBelowA⟩
    · have eq := Subtype.ext (show x.val = qb.val from atB)
      subst x
      exact ⟨fun ⟨_,above,_⟩ => (not_le_of_gt above) (maxB above.le),
        noLowerBeat qb cBelowB dBelowB⟩
    · have eq := Subtype.ext (show x.val = qc.val from atC)
      subst x
      exact ⟨noUpperBeat qc cBelowA cBelowB,
        fun ⟨_,below,_⟩ => (not_le_of_gt below) (minC below.le)⟩
    · have eq := Subtype.ext (show x.val = qd.val from atD)
      subst x
      exact ⟨noUpperBeat qd dBelowA dBelowB,
        fun ⟨_,below,_⟩ => (not_le_of_gt below) (minD below.le)⟩
  let choose (p : P) : Q := if p = a then qa else if p = b then qb else if p = d then qd else qc
  have onA : choose a = qa := by simp [choose]
  have onB : choose b = qb := by
    have unequal : b ≠ a := fun eq => notBA (le_of_eq eq)
    simp [choose,unequal]
  have onD : choose d = qd := by simp [choose,dNeA,dNeB]
  have onC : choose c = qc := by simp [choose,cNeA,cNeB,different]
  let retract : P →o Q := ⟨choose,fun x y before => by
    rcases lt_or_eq_of_le before with lt | eq
    · have nonMinY : ¬ IsMin y := fun min => (not_le_of_gt lt) (min lt.le)
      have xNotA : x ≠ a := fun eq => (not_le_of_gt (eq ▸ lt)) (maxA (eq ▸ lt.le))
      have xNotB : x ≠ b := fun eq => (not_le_of_gt (eq ▸ lt)) (maxB (eq ▸ lt.le))
      rcases nonminimal y nonMinY with atA | atB
      · rw [atA,onA]
        unfold choose
        rw [ite_eq_right xNotA,ite_eq_right xNotB]
        split
        · exact dA
        · exact cA
      · rw [atB,onB]
        unfold choose
        rw [ite_eq_right xNotA,ite_eq_right xNotB]
        split
        · exact dB
        · exact cB
    · exact le_of_eq (congrArg choose eq)⟩
  let inc : Q →o P := ⟨Subtype.val,fun _ _ le => le⟩
  have fix (x : Q) : retract (inc x) = x := by
    change choose x.val = x
    rcases x.property with atA | atB | atC | atD
    · rw [atA,onA]
      exact Subtype.ext atA.symm
    · rw [atB,onB]
      exact Subtype.ext atB.symm
    · rw [atC,onC]
      exact Subtype.ext atC.symm
    · rw [atD,onD]
      exact Subtype.ext atD.symm
  let topo : TopologicalSpace Q := Topology.upperSet Q
  have hop : @Topology.IsUpperSet Q topo inferInstance := ⟨rfl⟩
  exact @not_contractible_of_noBeat Q inferInstance topo hop inferInstance inferInstance noBeat
    (contractible_of_order_retract retract inc fix contracts)

#print axioms two_nonminimal_unique_shared_lower_of_contractible

end FiniteTopology.MarkedOrder.ThirteenOneSide
