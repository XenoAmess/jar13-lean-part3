module

public import FiniteTopologyR865Original723TwoCommonMaxima
public import FiniteTopologyR865Original723CommonMaximalLink
public import FiniteTopologyR865OriginalOneBeatOneMiddleFloor
public import ThirteenNoBeatShapeSupport
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure
open ThirteenNoBeatLayout (noWeakPoint_of_noBeat_two_minima_middle_le_three)
open R865DeepSixThreshold.RepeatedMiddle

private theorem least_of_contractible_extension_of_antichain
    {U : Type} [PartialOrder U] {v : U} (minimal : IsMin v)
    (antichain : ∀ {a b : U}, a ≠ v → b ≠ v → a ≤ b → a = b)
    (contractible : ContractibleSpace (WithUpperSet U)) : ∀ z : U, v ≤ z := by
  intro y
  by_contra absent
  have yne : y ≠ v := fun eq => absent eq.ge
  have isolated (z : U) (relation : z ≤ y ∨ y ≤ z) : z = y := by
    by_cases zv : z = v
    · subst z
      exact (relation.elim absent (fun h => absent (minimal h))).elim
    · exact relation.elim (antichain zv yne) (fun h => (antichain yne zv h).symm)
  exact yne (eq_of_isolated_in_contractible_upper contractible y isolated v).symm

theorem original_723_no_two_cover_analytically
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {x v : P}
    (beat : UpBeat v ∨ DownBeat v) (clean : NoBeat {y : P // y ≠ v})
    (shape : letI : Fintype {y : P // y ≠ v} := Fintype.ofFinite _
      (minima {y : P // y ≠ v}).card = 2 ∧ (middle {y : P // y ≠ v}).card = 3 ∧
        (maxima {y : P // y ≠ v}).card = 7)
    (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) : False := by
  classical
  let Q := {y : P // y ≠ v}
  letI : Fintype Q := Fintype.ofFinite _
  have away : x ≠ v := fun eq => notBeat (eq.symm ▸ beat)
  let X : Q := ⟨x,away⟩
  obtain ⟨two,three,seven⟩ := shape
  change (minima Q).card = 2 at two
  change (middle Q).card = 3 at three
  change (maxima Q).card = 7 at seven
  have noWeak := noWeakPoint_of_noBeat_two_minima_middle_le_three clean two three.le
  obtain ⟨d, attached⟩ : ∃ d, BeatDominatedBy v d := by
    rcases beat with ⟨d,vd,least⟩ | ⟨d,dv,greatest⟩
    · exact ⟨d,Or.inl ⟨vd,least⟩⟩
    · exact ⟨d,Or.inr ⟨dv,greatest⟩⟩
  have eq : d = x := by
    by_contra apart
    exact noWeak X (attached.commute_weakDeletion apart away point).1
  subst d
  have mids {j k : Q} (jm : IsMiddle j) (km : IsMiddle k) : ¬ j < k :=
    middle_incomparable_of_two_minima_at_most_three_middle clean two.le three.le jm km
  have minBelow {j k : Q} (jm : IsMin j) (kn : ¬ IsMin k) : j < k :=
    every_minimum_below_of_two_minima clean two.le jm kn
  have oldLower (absent : ¬ v < x) : ¬ ContractibleSpace (WithUpperSet {y : P // y < x}) := by
    intro con
    let e : {y : P // y < x} ≃o {y : Q // y < X} :=
      ⟨⟨fun y => ⟨⟨y.val,fun eq => absent (eq ▸ y.property)⟩,y.property⟩,
        fun y => ⟨y.val.val,y.property⟩,fun _ => rfl,fun _ => rfl⟩, Iff.rfl⟩
    exact noWeak X (Or.inl ((upperSetHomeomorph e).contractibleSpace_iff.mp con))
  have oldUpper (absent : ¬ x < v) : ¬ ContractibleSpace (WithUpperSet {y : P // x < y}) := by
    intro con
    let e : {y : P // x < y} ≃o {y : Q // X < y} :=
      ⟨⟨fun y => ⟨⟨y.val,fun eq => absent (eq ▸ y.property)⟩,y.property⟩,
        fun y => ⟨y.val.val,y.property⟩,fun _ => rfl,fun _ => rfl⟩, Iff.rfl⟩
    exact noWeak X (Or.inr ((upperSetHomeomorph e).contractibleSpace_iff.mp con))
  rcases attached with ⟨vx,anchor⟩ | ⟨xv,anchor⟩
  · rcases point with lower | upper
    · by_cases minX : IsMin X
      · refine notBeat (Or.inr ⟨v,vx,?_⟩)
        intro y yx
        by_cases ey : y = v
        · exact ey.le
        · exact (minX.not_lt (show (⟨y,ey⟩ : Q) < X from yx)).elim
      · by_cases maxX : IsMax X
        · have maximal : IsMax x := by
            intro y xy
            by_cases ey : y = v
            · subst y
              exact vx.le
            · exact (maxX (show X ≤ (⟨y,ey⟩ : Q) from xy) : y ≤ x)
          have low := ordinary_le_succ_of_maximal_deletion maximal before after
          omega
        · let L := {y : P // y < x}
          let pin : Lᵒᵈ := OrderDual.toDual ⟨v,vx⟩
          have minimum : IsMin pin := by
            intro y hy
            rcases lt_or_eq_of_le (show v ≤ (OrderDual.ofDual y).val from hy) with strict | same
            · have xy := anchor (OrderDual.ofDual y).val strict
              exact ((OrderDual.ofDual y).property.not_ge xy).elim
            · exact same.ge
          have antichain {a b : Lᵒᵈ} (av : a ≠ pin) (bv : b ≠ pin) (ab : a ≤ b) : a = b := by
            let A := OrderDual.ofDual a
            let B := OrderDual.ofDual b
            have Aold : A.val ≠ v := fun h => av (Subtype.ext h)
            have Bold : B.val ≠ v := fun h => bv (Subtype.ext h)
            rcases lt_or_eq_of_le (show B.val ≤ A.val from ab) with edge | same
            · exact (mids ⟨fun minimal => minimal.not_lt (show (⟨B.val,Bold⟩ : Q) <
                ⟨A.val,Aold⟩ from edge),fun maximal => maximal.not_lt (show (⟨A.val,Aold⟩ : Q) < X from A.property)⟩
                ⟨minX,maxX⟩ (show (⟨A.val,Aold⟩ : Q) < X from A.property)).elim
            · exact Subtype.ext same.symm
          have dualCon := (contractible_upperSet_orderDual_iff L).mpr lower
          have least := least_of_contractible_extension_of_antichain minimum antichain dualCon
          exact notBeat (Or.inr ⟨v,vx,fun y h => least (OrderDual.toDual (⟨y,h⟩ : L))⟩)
    · exact oldUpper vx.not_gt upper
  · rcases point with lower | upper
    · exact oldLower xv.not_gt lower
    · by_cases maxX : IsMax X
      · refine notBeat (Or.inl ⟨v,xv,?_⟩)
        intro y xy
        by_cases ey : y = v
        · exact ey.ge
        · exact (maxX.not_lt (show X < (⟨y,ey⟩ : Q) from xy)).elim
      · let U := {y : P // x < y}
        let pin : U := ⟨v,xv⟩
        have minimum : IsMin pin := by
          intro y yv
          rcases lt_or_eq_of_le yv with strict | same
          · exact (y.property.not_ge (anchor y.val strict)).elim
          · exact same.ge
        by_cases minX : IsMin X
        · let Subs := {y : U // y ≠ pin}
          let old (y : Subs) : Q := ⟨y.val.val,fun eq => y.property (Subtype.ext eq)⟩
          have noChain : HeightLEOne Subs := by
            intro i j k ij jk
            have xj : X < old j := j.val.property
            have xi : X < old i := i.val.property
            have im : IsMiddle (old i) := ⟨fun min => min.not_lt xi,
              fun max => max.not_lt (show old i < old j from ij)⟩
            have jm : IsMiddle (old j) := ⟨fun min => min.not_lt xj,
              fun max => max.not_lt (show old j < old k from jk)⟩
            exact mids im jm (show old i < old j from ij)
          let toSubs (y : Q) (xy : X < y) : Subs :=
            ⟨⟨y.val,xy⟩,fun eq => y.property (congrArg Subtype.val eq)⟩
          obtain ⟨fold⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
          have ord := before.of_homotopyEquiv fold.symm
          have tight : HasOrdinaryCategory (WithLowerSet Q) (maxima Q).card := seven.symm ▸ ord
          obtain ⟨a,b,ab,am,bm,shared⟩ := two_maxima_above_all_middle_of_tight_723_core clean two three tight
          obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (show 1 < (middle Q).card by omega)
          have lowI := (mem_middle.mp im : IsMiddle i)
          have lowJ := (mem_middle.mp jm : IsMiddle j)
          have xi := minBelow minX lowI.1
          have xj := minBelow minX lowJ.1
          have ia := (shared lowI).1
          have jb := (shared lowJ).2
          let A := toSubs a (xi.trans ia)
          let B := toSubs b (xj.trans jb)
          let I := toSubs i xi
          let J := toSubs j xj
          have twoSubs : ∃ p q : Subs, p ≠ q ∧ ¬ IsMax p ∧ ¬ IsMax q := by
            refine ⟨I,J,fun h => ij (Subtype.ext (congrArg (fun z : Subs => z.val.val) h)),
              fun h => h.not_lt (show I < A from ia),fun h => h.not_lt (show J < B from jb)⟩
          have columns : ∃ p q : Subs, p ≠ q ∧ ∀ i : Subs, ¬ IsMax i → i < p ∧ i < q := by
            refine ⟨A,B,fun h => ab (Subtype.ext (congrArg (fun z : Subs => z.val.val) h)),?_⟩
            intro y yNotMax
            obtain ⟨z,yz⟩ := not_isMax_iff.mp yNotMax
            have ym : IsMiddle (old y) :=
              ⟨fun min => min.not_lt (show X < old y from y.val.property),
                fun max => max.not_lt (show old y < old z from yz)⟩
            exact shared ym
          have least := least_of_contractible_common_maximal_extension minimum noChain twoSubs columns upper
          exact notBeat (Or.inl ⟨v,xv,fun y xy => least (⟨y,xy⟩ : U)⟩)
        · have antichain {a b : U} (av : a ≠ pin) (bv : b ≠ pin) (ab : a ≤ b) : a = b := by
            have Aold : a.val ≠ v := fun h => av (Subtype.ext h)
            have Bold : b.val ≠ v := fun h => bv (Subtype.ext h)
            rcases lt_or_eq_of_le ab with edge | same
            · have aMid : IsMiddle (⟨a.val,Aold⟩ : Q) :=
                ⟨fun min => min.not_lt (show X < (⟨a.val,Aold⟩ : Q) from a.property),
                  fun max => max.not_lt (show (⟨a.val,Aold⟩ : Q) < ⟨b.val,Bold⟩ from edge)⟩
              exact (mids ⟨minX,maxX⟩ aMid (show X < (⟨a.val,Aold⟩ : Q) from a.property)).elim
            · exact same
          have least := least_of_contractible_extension_of_antichain minimum antichain upper
          exact notBeat (Or.inl ⟨v,xv,fun y xy => least (⟨y,xy⟩ : U)⟩)

#print axioms original_723_no_two_cover_analytically

end FiniteTopology.WeakTwoThirteenSevenTwoModern
