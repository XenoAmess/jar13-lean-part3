module

public import FiniteTopologyLSWeakDeletionHighTargetMaximalCompression
public import FiniteTopologyLSBinaryAnchorBlockers
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions

@[expose] public section

/-! The geometry and tight-category argument for maximal-support compression. -/

namespace FiniteTopology

open Set Topology ObstructionStructure




universe u v

/-- Keeping all nonmaxima leaves every remaining point's minimality unchanged. -/
theorem isMin_subtype_iff_of_containing_nonmaxima
    {C : Type v} [PartialOrder C] {S : Set C}
    (keep : ∀ p, ¬ IsMax p → p ∈ S) (p : S) :
    IsMin p ↔ IsMin p.val := by
  constructor
  · intro minimum y yp
    by_contra py
    have lt := lt_of_le_not_ge yp py
    exact py (minimum (show (⟨y, keep y fun maximal => maximal.not_lt lt⟩ : S) ≤ p from yp))
  · intro minimum y yp
    exact minimum yp

/-- Keeping all strict-lower types leaves the maximality of every retained
point unchanged. -/
theorem isMax_subtype_iff_of_maximal_strict_lower_representatives
    {C : Type v} [PartialOrder C] {S : Set C}
    (keep : ∀ p, ¬ IsMax p → p ∈ S)
    (repr : ∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q)
    (p : S) : IsMax p ↔ IsMax p.val := by
  classical
  constructor
  · intro maximum y py
    by_contra yp
    have pt := lt_of_le_not_ge py yp
    by_cases hy : y ∈ S
    · exact yp (maximum (show p ≤ (⟨y, hy⟩ : S) from py))
    · have my : IsMax y := Classical.byContradiction fun no => hy (keep y no)
      obtain ⟨r, hr, _, same⟩ := repr y my
      have pr := (same p.val).mp pt
      exact (not_le_of_gt pr) (maximum (show p ≤ (⟨r, hr⟩ : S) from pr.le))
  · intro maximum y py
    exact maximum py

/-- Every lower strict neighbourhood of a retained point is unchanged by
maximal-support compression. In particular compression creates no down beat. -/
theorem not_downBeat_subtype_of_containing_nonmaxima
    {C : Type v} [PartialOrder C] {S : Set C}
    (keep : ∀ p, ¬ IsMax p → p ∈ S) (core : NoBeat C) (p : S) :
    ¬ DownBeat p := by
  rintro ⟨u, up, greatest⟩
  refine (core p.val).2 ⟨u.val, up, fun z zp => ?_⟩
  have zm : ¬ IsMax z := fun m => m.not_lt zp
  exact greatest (⟨z, keep z zm⟩ : S) zp

/-- A least strict upper neighbour created by deleting duplicate representatives
must be maximal. Thus the native geometry test can forbid a least upper
neighbour anywhere in the six-point base. -/
theorem not_upBeat_with_nonmaximal_witness_of_maximal_compression
    {C : Type v} [PartialOrder C] {S : Set C}
    (keep : ∀ p, ¬ IsMax p → p ∈ S)
    (repr : ∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q)
    (core : NoBeat C) {p u : S} (notMax : ¬ IsMax u.val)
    (pu : p < u) (least : ∀ z : S, p < z → u ≤ z) : False := by
  classical
  refine (core p.val).1 ⟨u.val, pu, fun z pz => ?_⟩
  by_cases hz : z ∈ S
  · exact least ⟨z, hz⟩ pz
  · have mz : IsMax z := Classical.byContradiction fun no => hz (keep z no)
    obtain ⟨r, hr, rm, same⟩ := repr z mz
    have pr := (same p.val).mp pz
    have ur : u.val ≤ r := least ⟨r, hr⟩ pr
    have ult : u.val < r := lt_of_le_of_ne ur (fun eq => notMax (eq.symm ▸ rm))
    exact ((same u.val).mpr ult).le

/-- An ambient binary witness computed in a compressed retract transfers
directly to the source categorical chart containing the designated pair. -/
theorem WeakDeletionOrderRetract.not_categoricalOpen_of_binary_pair
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) {a b : C}
    (obstruction : BinaryChartObstruction {z : C | z ≤ a ∨ z ≤ b})
    {U : Set (WithLowerSet P)} (aU : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (bU : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  intro categorical
  let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
  have lower : IsLowerSet S := fun _ _ le mem =>
    IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1 (diagram.toSource.monotone le) mem
  have sub : {z : C | z ≤ a ∨ z ≤ b} ⊆ S :=
    fun _ inside => inside.elim (fun le => lower le aU) (fun le => lower le bU)
  rcases obstruction with one | two
  · obtain ⟨c, edges, cycle, support, nonzero⟩ := one
    obtain ⟨extension, agrees⟩ := WeakDeletionOrderRetract.liftOne diagram weak c
    obtain ⟨potential, exactOn⟩ := extension.exact_on_categoricalOpen categorical
    let g (y : C) := potential (diagram.toSource y)
    apply nonzero
    rw [List.map_congr_left (g := fun e => g e.1 + g e.2)]
    · exact cycle g
    · intro e mem
      obtain ⟨le, right⟩ := support e mem
      have inS := sub right
      exact (agrees e.1 e.2).symm.trans
        (exactOn (diagram.toSource.monotone le) (lower le inS) inS)
  · obtain ⟨c, triangles, cycle, support, nonzero⟩ := two
    obtain ⟨extension, agrees⟩ := WeakDeletionOrderRetract.liftTwo diagram weak c
    obtain ⟨potential, exactOn⟩ := extension.exact_on_categoricalOpen categorical
    have exactS : c.ExactOnSet S := by
      refine ⟨fun a b => potential (diagram.toSource a) (diagram.toSource b), ?_⟩
      intro a b c ab bc aS bS cS
      exact (agrees a b c).symm.trans (exactOn
        (diagram.toSource.monotone ab) (diagram.toSource.monotone bc) aS bS cS)
    exact c.not_exactOnSet_of_cycle_pairing lower triangles cycle
      (fun t ht => sub (support t ht)) nonzero exactS

/-- At maximal ordinary category, the compressed pair certificates imply
ordinary nonrise. A compressed categorical pair makes the target ordinary
category non-tight. A binary obstruction to the specified pair instead
separates its images in every source chart. -/
theorem ordinary_category_le_of_maximal_compression_pair_certificates
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {a : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    (certify : ∀ i j : C, IsMax i → IsMax j → i ≠ j →
      ∃ (S : Set C) (hi : i ∈ S) (hj : j ∈ S)
        (_ : ∀ p, ¬ IsMax p → p ∈ S)
        (_ : ∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q),
        (∃ p q : S, IsMax p ∧ IsMax q ∧ p ≠ q ∧
          IsCategoricalOpen {x : WithLowerSet S | x.ofLowerSet ≤ p ∨ x.ofLowerSet ≤ q}) ∨
        BinaryChartObstruction {z : S | z ≤ ⟨i, hi⟩ ∨ z ≤ ⟨j, hj⟩}) :
    (maxima C).card ≤ a := by
  apply maxima_card_le_of_separating_weakDeletion_charts diagram ?_ before.1
  intro i j im jm different U hiU hjU categorical
  obtain ⟨S, hi, hj, keep, repr, merge | separate⟩ := certify i j im jm different
  · obtain ⟨p, q, pm, qm, pq, merged⟩ := merge
    have pm' := (isMax_subtype_iff_of_maximal_strict_lower_representatives keep repr p).mp pm
    have qm' := (isMax_subtype_iff_of_maximal_strict_lower_representatives keep repr q).mp qm
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair pm' qm'
      (fun eq => pq (Subtype.ext eq)) (isCategoricalOpen_pair_of_maximal_compression keep merged)
    have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨i, mem_maxima.mpr im⟩
    exact after.2 _ (by omega) cover
  · exact (diagram.compress_maximal_strict_lower keep repr).not_categoricalOpen_of_binary_pair
      weak separate hiU hjU categorical

#print axioms WeakDeletionOrderRetract.not_categoricalOpen_of_binary_pair
#print axioms isMin_subtype_iff_of_containing_nonmaxima
#print axioms isMax_subtype_iff_of_maximal_strict_lower_representatives
#print axioms not_downBeat_subtype_of_containing_nonmaxima
#print axioms not_upBeat_with_nonmaximal_witness_of_maximal_compression
#print axioms ordinary_category_le_of_maximal_compression_pair_certificates

end FiniteTopology
