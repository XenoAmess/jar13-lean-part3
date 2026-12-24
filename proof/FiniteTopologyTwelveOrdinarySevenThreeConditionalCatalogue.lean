module

public import FiniteTopologyTwelveOrdinarySevenThreeStructuralReduction
public import FiniteTopologyTwelveOrdinarySevenThreeOriginalActualRealizations
public import FiniteTopologyModernThirteenDeepSevenSameTwelveFourLegacyMarkedRegrowth

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 14000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open Topology TwelveDeepSevenFour
open TwelveOrdinarySevenThree

def representatives : List Rows :=
  [TwelveSevenThreeRealization0.source, TwelveSevenThreeRealization1.source]

/-- Coverage by the rows from the four original maxima bands. -/
abbrev ParentGeometryCover (geometry : List Rows) : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P],
    Fintype.card P = 11 → orderComponentCount P = 1 →
    HasOrdinaryCategory (WithLowerSet P) 7 →
    ∃ row ∈ geometry, ∃ order : StrictOrder 11 row, Nonempty (CategoryOrder order ≃o P)

/-- The parent screen assigns each geometry row a retained place or a six-chart exclusion. -/
abbrev ParentScreen (geometry parents : List Rows) : Prop :=
  ∀ {row : Rows}, row ∈ geometry →
    row ∈ parents ∨ ∀ order : StrictOrder 11 row,
      ¬ HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) 7

abbrev TargetDenials (deniedTargets : List Rows) : Prop :=
  ∀ {target : Rows}, target ∈ deniedTargets → ∀ order : StrictOrder 11 target,
    ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) 3

/-- Each original regrowth route supplies a marked realization or a deletion to a denied row. -/
abbrev ParentRouteCases (parents deniedTargets : List Rows) : Prop :=
  ∀ {parent : Rows}, parent ∈ parents → ∀ {mark : Fin 11} {inserted : DownUpDescriptor},
    (mark,inserted) ∈ markedParentRegrowth 11 parent →
    ∀ source : StrictOrder 12 (appendDownUp 11 parent inserted),
      (∃ row ∈ deniedTargets, ∃ target : StrictOrder 11 row,
        Nonempty (CategoryOrder target ≃o {p : CategoryOrder source // p ≠ mark.castSucc})) ∨
      (∃ row ∈ representatives, ∃ model : StrictOrder 12 row,
        ∃ iso : CategoryOrder model ≃o CategoryOrder source, iso (Fin.last 11) = mark.castSucc)

theorem retained_ordinary_seven_parent {geometry parents : List Rows}
    (covers : ParentGeometryCover geometry) (screen : ParentScreen geometry parents)
    (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
    (size : Fintype.card P = 11) (connected : orderComponentCount P = 1)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) 7) :
    ∃ row ∈ parents, ∃ old : StrictOrder 11 row, Nonempty (CategoryOrder old ≃o P) := by
  obtain ⟨row, inGeometry, order, ⟨labels⟩⟩ := covers P size connected ordinary
  rcases screen inGeometry with retained | excluded
  · exact ⟨row, retained, order, ⟨labels⟩⟩
  · exact (excluded order (ordinary.of_homeomorph (lowerSetHomeomorph labels))).elim

theorem covers_from_parent {parents deniedTargets : List Rows}
    (routes : ParentRouteCases parents deniedTargets) (denials : TargetDenials deniedTargets)
    {parent : Rows} (listed : parent ∈ parents) {mark : Fin 11} {inserted : DownUpDescriptor}
    (generated : (mark,inserted) ∈ markedParentRegrowth 11 parent)
    (source : StrictOrder 12 (appendDownUp 11 parent inserted))
    (ordinary : HasOrdinaryCategory
      (WithLowerSet {p : CategoryOrder source // p ≠ mark.castSucc}) 3) :
    ∃ row ∈ representatives, ∃ model : StrictOrder 12 row,
      ∃ iso : CategoryOrder model ≃o CategoryOrder source, iso (Fin.last 11) = mark.castSucc := by
  rcases routes listed generated source with ⟨row, listed, target, ⟨labels⟩⟩ | realized
  · exact (denials listed target (ordinary.of_homeomorph (lowerSetHomeomorph labels)).1).elim
  · exact realized

private def restrictedOrderIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (iso : P ≃o Q) {x : P} {y : Q} (atMark : iso x = y) :
    {p : P // p ≠ x} ≃o {q : Q // q ≠ y} :=
  ⟨⟨fun p => ⟨iso p.val, fun h => p.property (iso.injective (h.trans atMark.symm))⟩,
    fun q => ⟨iso.symm q.val, fun h => q.property ((iso.apply_symm_apply q.val).symm.trans
      ((congrArg iso h).trans atMark))⟩,
    fun p => Subtype.ext (iso.symm_apply_apply p.val),
    fun q => Subtype.ext (iso.apply_symm_apply q.val)⟩,
    fun {_ _} => iso.le_iff_le⟩

theorem covers_actual_twelve_seven_three_of_parent_regrowth {geometry parents deniedTargets : List Rows}
    (covers : ParentGeometryCover geometry) (screen : ParentScreen geometry parents)
    (routes : ParentRouteCases parents deniedTargets) (denials : TargetDenials deniedTargets)
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 12) (profile : HasAtlasProfile M 7 1 3 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark)) :
    ∃ row ∈ representatives, ∃ order : StrictOrder 12 row,
      ∃ iso : CategoryOrder order ≃o M.Point, iso (Fin.last 11) = M.mark := by
  classical
  obtain ⟨y, away, dominates, parentSize, parentConnected, parentOrdinary⟩ :=
    twelve_seven_three_parent_of_beat_dominated_by_mark M size profile irreducible
  let P := {p : M.Point // p ≠ y}
  letI : Fintype P := Fintype.ofFinite P
  have cardP : Fintype.card P = 11 := Nat.card_eq_fintype_card.symm.trans parentSize
  obtain ⟨parent, parentListed, old, ⟨labels⟩⟩ :=
    retained_ordinary_seven_parent covers screen P cardP parentConnected parentOrdinary
  obtain ⟨_, _, _, endpoints⟩ := profile
  obtain ⟨weak, before, after⟩ := endpoints.holds
  have absent : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
    intro beat
    obtain ⟨equivalence⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    exact before.1.2 3 (by decide) (after.1.1.of_homotopyEquiv equivalence)
  obtain ⟨mark, inserted, generated, source, iso, atMark⟩ :=
    exists_markedParentRegrowth_of_dominatedBeat old away dominates labels weak absent irreducible
  let deletion := restrictedOrderIso iso atMark
  have targetOrdinary := after.1.of_homeomorph (lowerSetHomeomorph deletion)
  obtain ⟨row, inRoster, model, relabel, keeps⟩ :=
    covers_from_parent routes denials parentListed generated source targetOrdinary
  exact ⟨row, inRoster, model, relabel.trans iso, (congrArg (fun p => iso p) keeps).trans atMark⟩

#print axioms retained_ordinary_seven_parent
#print axioms covers_from_parent
#print axioms covers_actual_twelve_seven_three_of_parent_regrowth

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySevenThree

open Topology TwelveSevenThreeParentRegrowth

private theorem row_of_iso {r s : Rows} (memR : r ∈ representatives)
    (memS : s ∈ representatives) (rOrder : StrictOrder 12 r) (sOrder : StrictOrder 12 s)
    (iso : CategoryOrder rOrder ≃o CategoryOrder sOrder) : r = s := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at memR memS
  rcases memR with rfl | rfl <;> rcases memS with rfl | rfl
  · rfl
  · have first : rOrder = TwelveSevenThreeRealization0.order := Subsingleton.elim _ _
    have second : sOrder = TwelveSevenThreeRealization1.order := Subsingleton.elim _ _
    subst rOrder
    subst sOrder
    exact False.elim (actual_representatives_not_orderIso ⟨iso⟩)
  · have first : rOrder = TwelveSevenThreeRealization1.order := Subsingleton.elim _ _
    have second : sOrder = TwelveSevenThreeRealization0.order := Subsingleton.elim _ _
    subst rOrder
    subst sOrder
    exact False.elim (actual_representatives_not_orderIso ⟨iso.symm⟩)
  · rfl

private theorem represented_row_realized {row : Rows} (seen : row ∈ representatives)
    (order : StrictOrder 12 row) : HasAtlasProfile (ofRows order (Fin.last 11)) 7 1 3 1 := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl
  · have stable : order = TwelveSevenThreeRealization0.order := Subsingleton.elim _ _
    subst order
    exact TwelveSevenThreeRealization0.original_actual_profile
  · have stable : order = TwelveSevenThreeRealization1.order := Subsingleton.elim _ _
    subst order
    exact TwelveSevenThreeRealization1.original_actual_profile

/-- The original marked classification with its archival coverage premises exposed. -/
theorem exact_actual_twelve_seven_three {geometry parents deniedTargets : List Rows}
    (covers : ParentGeometryCover geometry) (screen : ParentScreen geometry parents)
    (routes : ParentRouteCases parents deniedTargets) (denials : TargetDenials deniedTargets)
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 12) :
    HasAtlasProfile M 7 1 3 1 ↔
      ∃! row, row ∈ representatives ∧ ∃ order : StrictOrder 12 row,
        ∃ iso : CategoryOrder order ≃o M.Point, iso (Fin.last 11) = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  constructor
  · intro profile
    have irreducible := twelve_seven_three_source_irreducible M size profile
    obtain ⟨row, listed, order, labels, mark⟩ :=
      covers_actual_twelve_seven_three_of_parent_regrowth covers screen routes denials
        M size profile irreducible
    refine ⟨row, ⟨listed, order, labels, mark⟩, ?_⟩
    rintro other ⟨present, otherOrder, otherLabels, _⟩
    exact row_of_iso present listed otherOrder order (otherLabels.trans labels.symm)
  · rintro ⟨row, ⟨listed, order, labels, mark⟩, _⟩
    let S := ofRows order (Fin.last 11)
    have profile : HasAtlasProfile S 7 1 3 1 := represented_row_realized listed order
    obtain ⟨changed, finite, connected, endpoint⟩ := profile
    letI : Finite S.Point := finite
    letI : Fintype S.Point := Fintype.ofFinite S.Point
    letI : DecidableEq S.Point := Classical.decEq S.Point
    exact ⟨changed, inferInstance, (orderComponentCount_congr labels).symm.trans connected,
      WeakDeletionProfiles.of_orderIso (M := S) (N := M) labels mark endpoint⟩

#print axioms exact_actual_twelve_seven_three

end FiniteTopology.MarkedOrder.TwelveOrdinarySevenThree
