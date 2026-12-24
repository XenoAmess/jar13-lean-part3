module

public import FiniteTopologyLSWeakDeletionHighTargetIdenticalLower
public import FiniteTopologyLSSubdivisionCover

@[expose] public section

/-! A finite set of strict lower types permits compression of maximal
vertices while retaining any marked pair. -/

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure


universe u v

/-- The strict support of a maximal point determines all its nonreflexive
comparisons. Admitting a representative of each type and retaining every
nonmaximum is enough for an order retraction. -/
theorem exists_orderRetraction_of_maximal_strict_lower_representatives
    {P : Type u} [PartialOrder P] {S : Set P}
    (keep : ∀ p, ¬ IsMax p → p ∈ S)
    (represented : ∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q) :
    ∃ r : P →o S, ∀ q : S, r q.val = q := by
  classical
  have choiceSpec (p : P) (hp : p ∉ S) :
      ∃ q : S, IsMax q.val ∧ ∀ t, t < p ↔ t < q.val := by
    have hmax : IsMax p := Classical.byContradiction fun no => hp (keep p no)
    obtain ⟨q, hq, max, same⟩ := represented p hmax
    exact ⟨⟨q, hq⟩, max, same⟩
  let choose (p : P) (hp : p ∉ S) : S := Classical.choose (choiceSpec p hp)
  let f (p : P) : S := if hp : p ∈ S then ⟨p, hp⟩ else choose p hp
  have fixed (p : S) : f p.val = p := by
    simp only [f, dif_pos p.property]
  have monotone : Monotone f := by
    intro p q pq
    rcases lt_or_eq_of_le pq with lt | rfl
    · have hp : p ∈ S := keep p fun max => max.not_lt lt
      by_cases hq : q ∈ S
      · simpa only [f, dif_pos hp, dif_pos hq] using
          (show (⟨p, hp⟩ : S) ≤ ⟨q, hq⟩ from pq)
      · have edge := (Classical.choose_spec (choiceSpec q hq)).2 p |>.mp lt
        simpa only [f, dif_pos hp, dif_neg hq] using
          (show (⟨p, hp⟩ : S) ≤ choose q hq from edge.le)
    · exact le_rfl
  exact ⟨⟨f, monotone⟩, fixed⟩

/-- A weak survivor retract can be compressed by identical maximal strict
lower sets while retaining any chosen maximal representatives. -/
noncomputable def WeakDeletionOrderRetract.compress_maximal_strict_lower
    {P : Type u} [PartialOrder P] {x : P} {C : Type v} [PartialOrder C]
    (diagram : WeakDeletionOrderRetract x C) {S : Set C}
    (keep : ∀ p, ¬ IsMax p → p ∈ S)
    (represented : ∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q) :
    WeakDeletionOrderRetract x S := by
  let witness := exists_orderRetraction_of_maximal_strict_lower_representatives keep represented
  let r := Classical.choose witness
  exact diagram.comp ⟨Subtype.val, fun _ _ less => less⟩ r (Classical.choose_spec witness)

/-- A merged pair of principal lower opens in a compression gives a merged
pair in the original order. All strict predecessors of a retained maximum
are nonmaximal and are retained, so the entire chart lifts. -/
theorem isCategoricalOpen_pair_of_maximal_compression
    {P : Type u} [PartialOrder P] {S : Set P}
    (keep : ∀ p, ¬ IsMax p → p ∈ S) {a b : S}
    (category : IsCategoricalOpen
      {x : WithLowerSet S | x.ofLowerSet ≤ a ∨ x.ofLowerSet ≤ b}) :
    IsCategoricalOpen {x : WithLowerSet P | x.ofLowerSet ≤ a.val ∨ x.ofLowerSet ≤ b.val} := by
  let V : Set (WithLowerSet S) := {x | x.ofLowerSet ≤ a ∨ x.ofLowerSet ≤ b}
  let W : Set (WithLowerSet P) := {x | x.ofLowerSet ≤ a.val ∨ x.ofLowerSet ≤ b.val}
  have preserved (p q : P) (qS : q ∈ S) (pq : p ≤ q) : p ∈ S := by
    rcases lt_or_eq_of_le pq with lt | rfl
    · exact keep p (fun max => max.not_lt lt)
    · exact qS
  have memS (y : W) : y.val.ofLowerSet ∈ S := y.property.elim
    (preserved _ _ a.property) (preserved _ _ b.property)
  let lift : W →o S := ⟨fun y => ⟨y.val.ofLowerSet, memS y⟩, fun _ _ h => h⟩
  let liftMap : C(W, WithLowerSet S) := (WithLowerSet.map lift).comp (liftLowerSubspace W)
  let toV : C(W, V) := ⟨fun y => ⟨liftMap y, y.property⟩, liftMap.continuous.subtype_mk _⟩
  let embed : S →o P := ⟨Subtype.val, fun _ _ h => h⟩
  let toP : C(WithLowerSet S, WithLowerSet P) := WithLowerSet.map embed
  obtain ⟨_, center, contract⟩ := category
  have hom := ((Homotopic.refl toV).hcomp contract).hcomp (Homotopic.refl toP)
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ h mem => mem.imp h.trans h.trans),
    toP center, ?_⟩
  exact hom

/-- Retain one representative of each maximal strict-lower type, keeping a
specified pair of maxima distinct. Only the pair can require an additional
representative of the same type. -/
theorem exists_maximal_compression_keeping_pair
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (fun a b : P => a < b)]
    (s : Finset P) (lower : ∀ p : P, p ∈ s ↔ ¬ IsMax p)
    {a b : P} (am : IsMax a) (bm : IsMax b) :
    let types := (maxima P).image (fun p => s.filter (· < p))
    ∃ S : Finset P, a ∈ S ∧ b ∈ S ∧
      (∀ p, ¬ IsMax p → p ∈ S) ∧
      (∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q) ∧
      S.card ≤ s.card + types.card + 1 := by
  classical
  let sig (p : P) := s.filter (· < p)
  let types := (maxima P).image sig
  let signatureOf (p : P) (mp : IsMax p) : types :=
    ⟨sig p, Finset.mem_image.mpr ⟨p, mem_maxima.mpr mp, rfl⟩⟩
  have witnesses (t : types) : ∃ p, IsMax p ∧ sig p = t.val := by
    obtain ⟨p, pm, equal⟩ := Finset.mem_image.mp t.property
    exact ⟨p, mem_maxima.mp pm, equal⟩
  let pick (t : types) := if sig a = t.val then a else
    if sig b = t.val then b else Classical.choose (witnesses t)
  have pick_spec (t : types) : IsMax (pick t) ∧ sig (pick t) = t.val := by
    by_cases first : sig a = t.val
    · simpa only [pick, if_pos first] using And.intro am first
    by_cases second : sig b = t.val
    · simpa only [pick, if_neg first, if_pos second] using And.intro bm second
    · simpa only [pick, if_neg first, if_neg second] using Classical.choose_spec (witnesses t)
  let kept := insert b (types.attach.image pick)
  let S := s ∪ kept
  have aq : pick (signatureOf a am) = a := by simp [pick, signatureOf]
  have aKeep : a ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨signatureOf a am, Finset.mem_attach _ _, aq⟩)))
  have bKeep : b ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
  change ∃ S : Finset P, a ∈ S ∧ b ∈ S ∧
    (∀ p, ¬ IsMax p → p ∈ S) ∧
    (∀ p, IsMax p → ∃ q ∈ S, IsMax q ∧ ∀ t, t < p ↔ t < q) ∧
    S.card ≤ s.card + types.card + 1
  refine ⟨S, aKeep, bKeep, fun p nmax => Finset.mem_union.mpr (Or.inl ((lower p).mpr nmax)), ?_, ?_⟩
  · intro p pm
    let t := signatureOf p pm
    let q := pick t
    have qKeep : q ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩)))
    have ⟨qm, same⟩ := pick_spec t
    have eq : sig q = sig p := same
    refine ⟨q, qKeep, qm, fun z => ?_⟩
    constructor
    · intro zp
      have zS := (lower z).mpr (fun maximal => maximal.not_lt zp)
      have hz : z ∈ sig p := Finset.mem_filter.mpr ⟨zS, zp⟩
      have hq : z ∈ sig q := eq.symm ▸ hz
      exact (Finset.mem_filter.mp hq).2
    · intro zq
      have zS := (lower z).mpr (fun maximal => maximal.not_lt zq)
      have hz : z ∈ sig q := Finset.mem_filter.mpr ⟨zS, zq⟩
      have hp : z ∈ sig p := eq ▸ hz
      exact (Finset.mem_filter.mp hp).2
  · have grow := Finset.card_insert_le b (types.attach.image pick)
    have image : (types.attach.image pick).card ≤ types.card := by
      simpa only [Finset.card_attach] using (Finset.card_image_le (s := types.attach) (f := pick))
    have add := Finset.card_union_le s kept
    change kept.card ≤ (types.attach.image pick).card + 1 at grow
    change S.card ≤ s.card + kept.card at add
    omega

#print axioms exists_orderRetraction_of_maximal_strict_lower_representatives
#print axioms WeakDeletionOrderRetract.compress_maximal_strict_lower

#print axioms isCategoricalOpen_pair_of_maximal_compression
#print axioms exists_maximal_compression_keeping_pair
end FiniteTopology
