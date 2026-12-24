module

public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSSubdivisionCover
public import FiniteTopologyLSWeakDeletionExtremeCoreReplacement
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 2400000

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima

universe u v

/-- A cover of the marked survivor pays at most one additional chart for
each maximal core point above the deleted label. -/
theorem hasCategoricalOpenCover_of_delete_and_upper_maxima
    {C : Type u} {P : Type v} [PartialOrder C] [Finite C] [PartialOrder P]
    (embed : C →o P) (ret : P →o C) (fixed : Function.LeftInverse ret embed)
    (p : C) (upper : Finset C) (enough : ∀ y, IsMax y → p ≤ y → y ∈ upper)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ embed p}) b) :
    HasCategoricalOpenCover (WithLowerSet C) (b + upper.card) := by
  classical
  let Q := {y : P // y ≠ embed p}
  let project : C(WithLowerSet Q,WithLowerSet C) :=
    WithLowerSet.map ⟨fun y => ret y.val, fun _ _ le => ret.monotone le⟩
  obtain ⟨charts,categorical,covers⟩ := cover
  have distinct {z : C} (avoid : ¬ p ≤ z) : embed z ≠ embed p :=
    fun equal => avoid (fixed.injective equal).symm.le
  let outside (i : Fin b) : Set (WithLowerSet C) :=
    {z | ∃ avoid : ¬ p ≤ z.ofLowerSet, WithLowerSet.toLowerSet
      (⟨embed z.ofLowerSet,distinct avoid⟩ : Q) ∈ charts i}
  have isCategorical (i : Fin b) : IsCategoricalOpen (outside i) := by
    have isOpen : IsOpen (outside i) := IsLowerSet.isOpen_iff_isLowerSet.mpr (by
      intro y z zy member
      obtain ⟨avoid,inside⟩ := member
      refine ⟨fun le => avoid (le.trans zy),?_⟩
      exact IsLowerSet.isOpen_iff_isLowerSet.mp (categorical i).1 (embed.monotone zy) inside)
    obtain ⟨_,point,deform⟩ := categorical i
    let move : outside i →o Q :=
      ⟨fun z => ⟨embed z.val.ofLowerSet,distinct z.property.choose⟩,fun _ _ le => embed.monotone le⟩
    let linear := (WithLowerSet.map move).comp (liftLowerSubspace (outside i))
    let included : C(outside i,charts i) :=
      ⟨fun z => ⟨linear z,z.property.choose_spec⟩,linear.continuous.subtype_mk _⟩
    have combined := ((Homotopic.refl included).hcomp deform).hcomp (Homotopic.refl project)
    have origin : project.comp ((⟨Subtype.val,continuous_subtype_val⟩ :
        C(charts i,WithLowerSet Q)).comp included) =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(outside i,WithLowerSet C)) := by
      ext z
      apply WithLowerSet.ofLowerSet.injective
      exact fixed z.val.ofLowerSet
    rw [origin] at combined
    exact ⟨isOpen,project point,combined⟩
  let labels : upper ≃ Fin upper.card := Fintype.equivFinOfCardEq (Fintype.card_coe upper)
  let extra (i : Fin upper.card) : Set (WithLowerSet C) :=
    Iic (WithLowerSet.toLowerSet (labels.symm i).val)
  let U : Fin (b + upper.card) → Set (WithLowerSet C) := Fin.addCases outside extra
  refine ⟨U,?_,?_⟩
  · refine Fin.addCases ?_ ?_
    · intro i
      simpa [U] using isCategorical i
    · intro i
      simpa [U,extra] using
        DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet (labels.symm i).val)
  · intro z
    by_cases above : p ≤ z.ofLowerSet
    · obtain ⟨y,zy,maximalInUpper⟩ := (Set.toFinite (Ici z.ofLowerSet)).exists_maximal ⟨z.ofLowerSet,le_rfl⟩
      have maximal : IsMax y := fun w yw => maximalInUpper (zy.trans yw) yw
      let pick : upper := ⟨y,enough y maximal (above.trans zy)⟩
      refine ⟨(labels pick).natAdd b,?_⟩
      simpa [U,extra,pick] using (show z ≤ WithLowerSet.toLowerSet y from zy)
    · obtain ⟨i,inside⟩ := covers (WithLowerSet.toLowerSet
        (⟨embed z.ofLowerSet,distinct above⟩ : Q))
      refine ⟨i.castAdd upper.card,?_⟩
      simpa [U] using (show z ∈ outside i from ⟨above,inside⟩)

/-- A large ordinary-category drop forces the deleted point to lie below
several maximal points of every source beat retract that retains it. -/
theorem BeatDeletionPath.maxima_above_mark_bound
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (mark : t) {a b : Nat}
    (source : HasOrdinaryCategory (WithLowerSet t) a)
    (survivor : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark.val}) b) :
    ∃ upper : Finset t, (∀ v, v ∈ upper ↔ IsMax v ∧ mark ≤ v) ∧
      a ≤ b + upper.card := by
  classical
  let upper := (maxima t).filter (fun y => mark ≤ y)
  have membership : ∀ v, v ∈ upper ↔ IsMax v ∧ mark ≤ v := by
    intro v
    simp only [upper,Finset.mem_filter,mem_maxima]
  obtain ⟨⟨fold,fixes⟩,_⟩ := path.retained_orderRetraction_and_lowerHomotopy
  let inc : t →o P := ⟨Subtype.val,fun _ _ le => le⟩
  let ret : P →o t := ⟨fun z => fold ⟨z,Finset.mem_univ _⟩,fun _ _ le => fold.monotone le⟩
  have fixed : Function.LeftInverse ret inc :=
    fun z => Subtype.ext (fixes ⟨z.val,Finset.mem_univ _⟩ z.property)
  have bound := hasCategoricalOpenCover_of_delete_and_upper_maxima inc ret fixed mark upper
    (fun y maximal above => (membership y).mpr ⟨maximal,above⟩) survivor
  exact ⟨upper,membership,Nat.le_of_not_gt fun tooSmall => source.2 _ tooSmall bound⟩

#print axioms hasCategoricalOpenCover_of_delete_and_upper_maxima
#print axioms BeatDeletionPath.maxima_above_mark_bound

end FiniteTopology
