module

public import FiniteTopologyModernTwoMiddleDeepLink
public import FiniteTopologyModernTwelveSevenCoreLevels

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology

open Topology ObstructionStructure

theorem contractible_comparable_path {P : Type*} [PartialOrder P] [Finite P]
    (contractible : ContractibleSpace (WithUpperSet P)) (a b : P) :
    Relation.ReflTransGen (fun x y : P => x ≤ y ∨ y ≤ x) a b := by
  obtain ⟨p, hom⟩ := (contractible_iff_id_nullhomotopic (WithUpperSet P)).mp contractible
  let base := WithUpperSet.ofUpperSet p
  have maps : (WithUpperSet.map (OrderHom.id : P →o P)).Homotopic
      (WithUpperSet.map (OrderHom.const P base)) := hom
  have fence := upperSet_homotopic_iff_eqvGen_le.mp maps
  have reaches {f g : P →o P} (steps : Relation.EqvGen (· ≤ ·) f g) (z : P) :
      (comparabilitySetoid P).r (f z) (g z) := by
    induction steps with
    | rel _ _ h => exact Relation.ReflTransGen.single (Or.inl (h z))
    | refl => exact (comparabilitySetoid P).refl _
    | symm _ _ _ ih => exact (comparabilitySetoid P).symm ih
    | trans _ _ _ _ _ left right => exact (comparabilitySetoid P).trans left right
  exact (comparabilitySetoid P).trans (reaches fence a) ((comparabilitySetoid P).symm (reaches fence b))

theorem contractible_isolated_eq {P : Type*} [PartialOrder P] [Finite P]
    (contractible : ContractibleSpace (WithUpperSet P)) (a b : P)
    (isolated : ∀ z, a ≤ z ∨ z ≤ a → a = z) : a = b := by
  have trace := contractible_comparable_path contractible a b
  induction trace with
  | refl => rfl
  | tail _ edge previous => exact isolated _ (previous.symm ▸ edge)

private theorem downBeat_of_height_one_parent {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (dominates : BeatDominatedBy y x)
    (height : HeightLEOne {z : P // z ≠ y})
    (contractible : ContractibleSpace (WithUpperSet {z : P // z < x})) : DownBeat x := by
  classical
  let L := {z : P // z < x}
  have distinct : x ≠ y := by
    rcases dominates with ⟨up,_⟩ | ⟨down,_⟩
    · exact up.ne.symm
    · exact down.ne
  have noStrict {a b : L} (ha : a.val ≠ y) (hb : b.val ≠ y) : ¬ a < b :=
    fun h => height
      (show (⟨a.val,ha⟩ : {z : P // z ≠ y}) < ⟨b.val,hb⟩ from h)
      (show (⟨b.val,hb⟩ : {z : P // z ≠ y}) < ⟨x,distinct⟩ from b.property)
  by_cases below : y < x
  · let yL : L := ⟨y,below⟩
    have maxY : IsMax yL := by
      intro z zy
      by_contra notBack
      have high : y < z.val := lt_of_le_not_ge zy notBack
      rcases dominates with ⟨_,least⟩ | ⟨up,_⟩
      · exact z.property.not_ge (least z.val high)
      · exact below.not_ge up.le
    refine ⟨y,below,fun w wx => ?_⟩
    let wL : L := ⟨w,wx⟩
    by_contra outside
    have off : w ≠ y := fun same => outside same.le
    have isolated (z : L) (related : wL ≤ z ∨ z ≤ wL) : wL = z := by
      by_cases equal : z.val = y
      · have zIsY : z = yL := Subtype.ext equal
        subst z
        rcases related with direct | reverse
        · exact (outside direct).elim
        · exact (maxY.eq_of_le reverse).symm
      · rcases related with forward | reverse
        · exact (lt_or_eq_of_le forward).elim (fun h => (noStrict off equal h).elim) id
        · exact (lt_or_eq_of_le reverse).elim (fun h => (noStrict equal off h).elim) Eq.symm
    exact outside (contractible_isolated_eq contractible wL yL isolated).le
  · letI := contractible
    obtain ⟨point⟩ : Nonempty (WithUpperSet L) := inferInstance
    let q := WithUpperSet.ofUpperSet point
    refine ⟨q.val,q.property,fun z zx => ?_⟩
    let zL : L := ⟨z,zx⟩
    have neq (v : L) : v.val ≠ y := fun equal => below (equal ▸ v.property)
    have isolated (w : L) (linked : zL ≤ w ∨ w ≤ zL) : zL = w := by
      rcases linked with forward | reverse
      · exact (lt_or_eq_of_le forward).elim (fun h => (noStrict (neq zL) (neq w) h).elim) id
      · exact (lt_or_eq_of_le reverse).elim (fun h => (noStrict (neq w) (neq zL) h).elim) Eq.symm
    exact (contractible_isolated_eq contractible zL q isolated).le

/-- Inserting a beat dominated by the marked vertex into a height-one parent
cannot give a weak non-beat mark. -/
theorem weak_is_beat_of_height_one_dominated_parent {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (dominates : BeatDominatedBy y x)
    (height : HeightLEOne {z : P // z ≠ y}) (weak : IsWeakPoint x) :
    UpBeat x ∨ DownBeat x := by
  rcases weak with lower | upper
  · exact Or.inr (downBeat_of_height_one_parent dominates height lower)
  · let x' := OrderDual.toDual x
    let y' := OrderDual.toDual y
    have swapped : BeatDominatedBy y' x' := dominates.symm
    have reversed : HeightLEOne {z : Pᵒᵈ // z ≠ y'} := fun {a b c} ab bc =>
      height (show (⟨c.val,c.property⟩ : {z : P // z ≠ y}) < ⟨b.val,b.property⟩ from bc)
        (show (⟨b.val,b.property⟩ : {z : P // z ≠ y}) < ⟨a.val,a.property⟩ from ab)
    exact Or.inl (downBeat_of_height_one_parent swapped reversed
      ((contractible_upperSet_orderDual_iff {z : P // x < z}).mpr upper))

namespace MarkedOrder

/-- In the case where a single ordinary beat deletion leaves a beat-free
eleven-point parent, only its three-minimum, one-middle, seven-maximum
shape can support an actual deep-seven transition. -/
theorem twelve_deep_seven_one_beat_parent_levels (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point] (size : Nat.card M.Point = 12)
    {b j : Nat} (actual : HasAtlasProfile M 7 2 b j) (y : M.Point)
    (beat : UpBeat y ∨ DownBeat y) (core : NoBeat {z : M.Point // z ≠ y}) :
    let Q := {z : M.Point // z ≠ y}
    ((minima Q).card, (maxima Q).card, (middle Q).card) = (3,7,1) := by
  classical
  let Q := {z : M.Point // z ≠ y}
  have dominated : BeatDominatedBy y M.mark := by
    obtain ⟨d, h⟩ : ∃ d, BeatDominatedBy y d := by
      rcases beat with ⟨d,h⟩ | ⟨d,h⟩
      · exact ⟨d, Or.inl h⟩
      · exact ⟨d, Or.inr h⟩
    exact twelve_seven_two_beat_dominated_by_mark M size actual h ▸ h
  have clean := actual.mark_nonbeat M
  obtain ⟨_, _, linked, endpoints⟩ := actual
  obtain ⟨weak, before, _⟩ := endpoints.holds
  have count : Fintype.card Q = 11 := by
    have c := deleteNatCard_add_one y
    change Nat.card Q + 1 = Nat.card M.Point at c
    rw [Nat.card_eq_fintype_card, size] at c
    omega
  have connected := (orderComponentCount_beatFold beat).symm.trans linked
  have deep := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp before
  have shape := deep_seven_eleven_point_core_levels core connected deep count
  have someMiddle : (middle Q).card ≠ 0 := by
    intro none
    have height : HeightLEOne Q := by
      intro a b c ab bc
      have bm : IsMiddle b := ⟨fun min => min.not_lt ab, fun max => max.not_lt bc⟩
      have pos := Finset.card_pos.mpr ⟨b, mem_middle.mpr bm⟩
      omega
    exact clean (weak_is_beat_of_height_one_dominated_parent dominated height weak)
  rcases shape with wanted | shallow | shallow
  · exact wanted
  · exact (someMiddle (congrArg (fun r : Nat × Nat × Nat => r.2.2) shallow)).elim
  · exact (someMiddle (congrArg (fun r : Nat × Nat × Nat => r.2.2) shallow)).elim

end MarkedOrder

#print axioms weak_is_beat_of_height_one_dominated_parent
#print axioms MarkedOrder.twelve_deep_seven_one_beat_parent_levels

end FiniteTopology