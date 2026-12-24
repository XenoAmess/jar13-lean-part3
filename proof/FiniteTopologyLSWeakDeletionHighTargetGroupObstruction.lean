module

public import FiniteTopologyLSWeakDeletionHighTargetMaximalCompressionGeometry
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions

@[expose] public section

/-! A finite family of obstructed unions of principal opens gives lower
bounds through assignments of maxima to source charts. -/

namespace FiniteTopology

open Set Topology


universe u v

/-- A binary obstruction on a survivor set rules out a source categorical
open containing the image of that set. -/
theorem WeakDeletionOrderRetract.not_categoricalOpen_of_binary_set
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) {T : Set C} (obstruction : BinaryChartObstruction T)
    {U : Set (WithLowerSet P)}
    (contains : ∀ z ∈ T, WithLowerSet.toLowerSet (diagram.toSource z) ∈ U) :
    ¬ IsCategoricalOpen U := by
  intro categorical
  let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
  have lower : IsLowerSet S := fun _ _ le mem =>
    IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1 (diagram.toSource.monotone le) mem
  have sub : T ⊆ S := contains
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

/-- If every assignment of the specified vertices to k chart labels leaves
an obstructed group with a common label, there is no k-chart source cover. -/
theorem WeakDeletionOrderRetract.no_cover_of_binary_obstruction_partition
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) {m k : Nat} (vertices : Fin m → C) (groups : Finset (Finset (Fin m)))
    (blocked : ∀ g ∈ groups,
      BinaryChartObstruction {z : C | ∃ i ∈ g, z ≤ vertices i})
    (partition : ∀ labels : Fin m → Fin k, ∃ g ∈ groups, ∃ c : Fin k, ∀ i ∈ g, labels i = c) :
    ¬ HasCategoricalOpenCover (WithLowerSet P) k := by
  classical
  rintro ⟨U, cat, cover⟩
  choose labels present using fun i : Fin m => cover (WithLowerSet.toLowerSet (diagram.toSource (vertices i)))
  obtain ⟨g, entry, c, uniform⟩ := partition labels
  refine diagram.not_categoricalOpen_of_binary_set weak (blocked g entry) ?_ (cat c)
  rintro z ⟨i, member, le⟩
  have hit := uniform i member ▸ present i
  exact IsLowerSet.isOpen_iff_isLowerSet.mp (cat c).1 (diagram.toSource.monotone le) hit

#print axioms WeakDeletionOrderRetract.not_categoricalOpen_of_binary_set
#print axioms WeakDeletionOrderRetract.no_cover_of_binary_obstruction_partition

end FiniteTopology