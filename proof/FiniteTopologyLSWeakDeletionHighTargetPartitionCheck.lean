module

public import FiniteTopologyLSWeakDeletionHighTargetGroupObstruction

@[expose] public section

/-! Finite checking of the assignments used by binary chart exclusions. -/

namespace FiniteTopology

open Set Topology

universe u v

def chartAssignments (m k : Nat) : List (Fin m → Fin k) :=
  match m with
  | 0 => [Fin.elim0]
  | q + 1 => (List.finRange k).flatMap fun c =>
      (chartAssignments q k).map fun assign => Fin.cases c assign

theorem mem_chartAssignments {m k : Nat} (assign : Fin m → Fin k) :
    assign ∈ chartAssignments m k := by
  induction m with
  | zero =>
      show assign ∈ [Fin.elim0]
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ q ih =>
      rw [chartAssignments, List.mem_flatMap]
      refine ⟨assign 0, List.mem_finRange _, List.mem_map.mpr ?_⟩
      refine ⟨fun i => assign i.succ, ih _, ?_⟩
      funext i
      exact Fin.cases rfl (fun a => by simp) i

def chartPartitionCheck {m : Nat} (k : Nat) (groups : List (List (Fin m))) : Bool :=
  (chartAssignments m k).all fun assign => groups.any fun group =>
    (List.finRange k).any fun c => group.all fun i => assign i == c

theorem chartPartitionCheck_sound {m k : Nat} {groups : List (List (Fin m))}
    (ok : chartPartitionCheck k groups = true) (assign : Fin m → Fin k) :
    ∃ group ∈ groups, ∃ c : Fin k, ∀ i ∈ group, assign i = c := by
  have tested := List.all_eq_true.mp ok assign (mem_chartAssignments assign)
  obtain ⟨group, inGroups, testGroup⟩ := List.any_eq_true.mp tested
  obtain ⟨c, _, inChart⟩ := List.any_eq_true.mp testGroup
  exact ⟨group, inGroups, c, fun i inGroup => beq_iff_eq.mp (List.all_eq_true.mp inChart i inGroup)⟩

/-- A checked finite chart partition certificate converts any family of
categorical-open blockers into a cover lower bound. This applies to
binary obstructions, finite map-move traps, and other chart blockers. -/
theorem no_cover_of_checked_chart_partition
    {X : Type u} [TopologicalSpace X] {m k : Nat} (vertices : Fin m → X)
    {groups : List (List (Fin m))}
    (blocks : ∀ g ∈ groups, ∀ {U : Set X}, (∀ i ∈ g, vertices i ∈ U) → ¬ IsCategoricalOpen U)
    (partition : chartPartitionCheck k groups = true) : ¬ HasCategoricalOpenCover X k := by
  classical
  rintro ⟨U, cat, cover⟩
  choose labels present using fun i : Fin m => cover (vertices i)
  obtain ⟨g, entry, c, one⟩ := chartPartitionCheck_sound partition labels
  apply blocks g entry _ (cat c)
  intro i mem
  rw [← one i mem]
  exact present i

/-- An exhaustive finite chart assignment check and the individual binary
group certificates give a lower bound on the source ordinary category. -/
theorem WeakDeletionOrderRetract.no_cover_of_checked_binary_partition
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) {m k : Nat} (vertices : Fin m → C)
    {groups : List (List (Fin m))}
    (obstructions : ∀ g ∈ groups, BinaryChartObstruction {z : C | ∃ i ∈ g, z ≤ vertices i})
    (partition : chartPartitionCheck k groups = true) :
    ¬ HasCategoricalOpenCover (WithLowerSet P) k := by
  refine no_cover_of_checked_chart_partition
    (fun i => WithLowerSet.toLowerSet (d.toSource (vertices i))) ?_ partition
  intro g entry U inside categorical
  refine d.not_categoricalOpen_of_binary_set weak (obstructions g entry) ?_ categorical
  rintro z ⟨i, mem, low⟩
  exact IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1 (d.toSource.monotone low) (inside i mem)

#print axioms mem_chartAssignments
#print axioms chartPartitionCheck_sound
#print axioms no_cover_of_checked_chart_partition
#print axioms WeakDeletionOrderRetract.no_cover_of_checked_binary_partition

end FiniteTopology