module

public import FiniteTopologyR865NineActualFirstRiseExcluded
public import FiniteTopologyR865TenTargetGeometry
public import FiniteTopologyR865ExceptionalTenUnpaddedTerminal
public import FiniteTopologyLSDiscreteMaxima

@[expose] public section

namespace FiniteTopology.R865TenTargetReplay

open Topology ObstructionStructure R865TenTargetGeometry

universe u

/-- The historical tall target geometry supplies representatives for this
part of the ten-point survivor catalogue. -/
def CoversOriginalTallSurvivors (bank : Array Rows) : Prop :=
  ∀ (Q : Type u) [PartialOrder Q] [Fintype Q] [DecidableEq Q],
    Fintype.card Q = 10 → orderComponentCount Q = 1 → NoBeat Q → ¬ HeightLEOne Q →
    3 ≤ (maxima Q).card → RecognizedTarget bank (P := Q)

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- An original witness can deny either the target profile or the proposed
actual source over that survivor. The slot allows both kinds of old proof. -/
def ExcludesSurvivorRow (r : Rows) : Prop :=
  ∀ {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {b : Nat} (floor : 3 ≤ b)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 b 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (order : StrictOrder 10 r) (labels : CategoryOrder order ≃o t), False

theorem identifies_exceptional_survivor {bank : Array Rows}
    (coverage : CoversOriginalTallSurvivors.{u} bank)
    (dispositions : ∀ r ∈ bank, r = R865ExceptionalTenUnpadded.exceptionalRow ∨
      ExcludesSurvivorRow.{u} r)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {b : Nat} (floor : 3 ≤ b)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 b 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (ten : Fintype.card t = 10) (connected : orderComponentCount t = 1)
    (core : NoBeat t) (tall : ¬ HeightLEOne t) :
    ∃ order : StrictOrder 10 R865ExceptionalTenUnpadded.exceptionalRow,
      Nonempty (CategoryOrder order ≃o t) := by
  have profile := path.survivor_orderCategoryDepthAt after
  have enough : 3 ≤ (maxima t).card := floor.trans
    (Nat.le_of_not_gt fun short => profile.1.2 _ short (hasCategoricalOpenCover_maxima t))
  obtain ⟨r, found, order, ⟨labels⟩⟩ := coverage t ten connected core tall enough
  have width : r.length = 10 :=
    (Fintype.card_fin r.length).symm.trans ((Fintype.card_congr labels.toEquiv).trans ten)
  obtain ⟨exactOrder, ⟨exactLabels⟩⟩ :
      ∃ supplied : StrictOrder 10 r, Nonempty (CategoryOrder supplied ≃o t) := by
    rw [← width]
    exact ⟨order, ⟨labels⟩⟩
  rcases dispositions r found with rfl | excludes
  · exact ⟨exactOrder, ⟨exactLabels⟩⟩
  · exact False.elim (excludes weak sourceCover floor after path exactOrder exactLabels)

theorem no_actual_first_cover_rise_through_eleven_of_original_ten_targets {bank : Array Rows}
    (coverage : CoversOriginalTallSurvivors.{u} bank)
    (dispositions : ∀ r ∈ bank, r = R865ExceptionalTenUnpadded.exceptionalRow ∨
      ExcludesSurvivorRow.{u} r)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 11) (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {b : Nat} (floor : 3 ≤ b)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 b 2) : False := by
  classical
  let Q := {z : P // z ≠ x}
  obtain ⟨_, t, core, path, conn, tall, _, _, lower⟩ :=
    first_cover_rise_survivor_ten_floor_of_nine_classification
      R865SortedCorePrefix.exceptional_nine_survivor_classification connected weak
      sourceCover (by decide : 1 < 2) after
  have deleted : Fintype.card Q = Fintype.card P - 1 := by
    change Fintype.card {z : P // z ≠ x} = Fintype.card P - 1
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have subsetCard : Fintype.card t ≤ Fintype.card Q := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ t
  rw [Nat.card_eq_fintype_card] at small
  have ten : Fintype.card t = 10 := by omega
  have deletedTen : Fintype.card Q = 10 := by omega
  have full : t = (Finset.univ : Finset Q) := by
    apply Finset.eq_of_subset_of_card_le path.subset
    rw [Finset.card_univ, deletedTen, ← Fintype.card_coe, ten]
  let forget : (Finset.univ : Finset Q) ≃o Q :=
    ⟨⟨Subtype.val, fun q => ⟨q, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  let coreAsTarget : t ≃o Q := full.symm ▸ forget
  obtain ⟨order, ⟨labels⟩⟩ := identifies_exceptional_survivor
    coverage dispositions weak sourceCover floor after path ten conn core tall
  have absent : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2 := by
    intro chart
    obtain ⟨_, _, stable, depth⟩ := after
    have bound := (leastStableSubdivisionDepth_le_iff stable 1).mpr ⟨chart, stable.2 1⟩
    rw [depth] at bound
    omega
  exact R865ExceptionalTenUnpadded.excludes_actual_loss_on_exceptional_ten_survivor
    (labels.trans coreAsTarget) weak sourceCover absent

#print axioms identifies_exceptional_survivor
#print axioms no_actual_first_cover_rise_through_eleven_of_original_ten_targets

end FiniteTopology.R865TenTargetReplay
