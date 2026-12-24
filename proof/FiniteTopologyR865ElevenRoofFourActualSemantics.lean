module

public import FiniteTopologyR865OriginalElevenRoofFirstCoverTransport
public import FiniteTopologyR865OriginalElevenMixedSurvivorTransport

@[expose] public section

namespace FiniteTopology.ThirteenActualElevenFourRoofResidualsClosed

open Topology
universe u

def OrdinaryFourAtMarkedCut (P : Type u) [PartialOrder P] (x : P) : Prop :=
  HasOrdinaryCategory (WithLowerSet P) 4 ∧
    HasOrdinaryCategory (WithLowerSet {z : P // z ≠ x}) 4

end FiniteTopology.ThirteenActualElevenFourRoofResidualsClosed

namespace FiniteTopology.R865OriginalElevenRoofFour

open Topology ObstructionStructure MaximalCensusReferee ThirteenRoofOrientation
open R865OriginalElevenRoofCovers
open ThirteenActualElevenFourRoofResidualsClosed (OrdinaryFourAtMarkedCut)
universe u

private theorem connected_dual {Q : Type u} [Preorder Q] [Nonempty Q]
    (connected : orderComponentCount Q = 1) : orderComponentCount Qᵒᵈ = 1 := by
  let start : Q := Classical.arbitrary Q
  apply orderComponentCount_eq_one_of_connected (OrderDual.toDual start)
  intro x
  have path := (orderComponentCount_eq_one_iff_connected start).mp connected (OrderDual.ofDual x)
  exact path.lift OrderDual.toDual (fun _ _ edge => edge.symm)

def MarkedResidualExcludesOtherOrdinary (row : Rows) : Prop :=
  ∀ {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P},
    Nat.card P ≤ 13 → IsWeakPoint x →
    (∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x) →
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 →
    (¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2) →
    ∀ {t : Finset {z : P // z ≠ x}}, BeatDeletionPath Finset.univ t →
      ∀ order : StrictOrder 11 row, (CategoryOrder order ≃o t) →
        OrdinaryFourAtMarkedCut P x ∧ OrdinaryFourAtMarkedCut Pᵒᵈ (OrderDual.toDual x)

inductive ModelDisposition (row : Rows) : Prop
  | firstCover (cover : ∀ order : StrictOrder 11 row,
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2)
  | mixedDenied (denial : ∀ order : StrictOrder 11 row,
      ¬ HasFirstMixedCocycleColouring (CategoryOrder order))
  | markedResidual (retained : MarkedResidualExcludesOtherOrdinary.{u} row)
  | disconnected (reject : ∀ order : StrictOrder 11 row,
      orderComponentCount (CategoryOrder order) ≠ 1)

def DispositionBank (models : List (Nat × Rows)) : Prop :=
  ∀ {index row}, (index, row) ∈ models → ModelDisposition.{u} row

theorem DispositionBank.append {left right : List (Nat × Rows)}
    (leftBank : DispositionBank.{u} left) (rightBank : DispositionBank.{u} right) :
    DispositionBank.{u} (left ++ right) := by
  intro index row listed
  rcases List.mem_append.mp listed with found | found
  · exact leftBank found
  · exact rightBank found

theorem ordinary_of_matched_model {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (connected : orderComponentCount t = 1)
    {row : Rows} (proof : ModelDisposition.{u} row)
    (matched : TallRoofRelabeling.matches (n := 11) row t) : OrdinaryFourAtMarkedCut P x := by
  cases proof with
  | firstCover cover =>
    have checked : FirstCoverRows [row] := by
      intro model listed order
      have same := List.mem_singleton.mp listed
      subst model
      exact cover order
    exact False.elim (missing
      (first_cover_of_matched_actual_survivor path checked List.mem_cons_self matched))
  | mixedDenied denial =>
    exact False.elim (excludes_matched_mixed_survivor weak first path matched denial)
  | markedResidual retained =>
    obtain ⟨order, direct | reversed⟩ := matched
    · obtain ⟨labels⟩ := direct
      exact (retained small weak rigid first missing path order labels).1
    · obtain ⟨labels⟩ := reversed
      let R := {z : Pᵒᵈ // z ≠ OrderDual.toDual x}
      let flipped : Finset R := t
      have pathDual : BeatDeletionPath (Finset.univ : Finset R) flipped := beatPath_dual path
      let dualLabels : CategoryOrder order ≃o flipped := labels.dual
      have rigidDual (y d : Pᵒᵈ) (different : OrderDual.toDual x ≠ y)
          (beat : BeatDominatedBy y d) : d = OrderDual.toDual x :=
        rigid (OrderDual.ofDual y) (OrderDual.ofDual d) different (dominated_of_dual beat)
      have missingDual : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision R 1)) 2 :=
        fun cover => missing (firstCover_dual cover)
      exact (retained (P := Pᵒᵈ) small (weakPoint_dual weak) rigidDual
        (firstCover_dual first) missingDual pathDual order dualLabels).2
  | disconnected reject =>
    obtain ⟨order, direct | reversed⟩ := matched
    · obtain ⟨labels⟩ := direct
      exact False.elim (reject order ((orderComponentCount_congr labels).trans connected))
    · obtain ⟨labels⟩ := reversed
      letI : Nonempty t := ⟨labels ⟨0, by decide⟩⟩
      exact False.elim (reject order
        ((orderComponentCount_congr labels.dual).trans (connected_dual connected)))

def GeometryBank (models : List (Nat × Rows)) : Prop :=
  ∀ (Q : Type u) [Fintype Q] [PartialOrder Q] [DecidableEq Q],
    Fintype.card Q = 11 → (maxima Q).card = 4 → 4 ≤ (minima Q).card →
      orderComponentCount Q = 1 → NoBeat Q → (¬ HeightLEOne Q) →
        ∃ index row, (index, row) ∈ models ∧ TallRoofRelabeling.matches (n := 11) row Q

/-- The original actual ordinary-four conclusion from complete geometric and
model certificates. Both possible smaller extremal layers are covered. -/
theorem ordinary_of_first_loss_of_banks
    {models : List (Nat × Rows)} (geometry : GeometryBank.{u} models)
    (bank : DispositionBank.{u} models)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (size : Fintype.card t = 11) (connected : orderComponentCount t = 1)
    (clean : NoBeat t) (tall : ¬ HeightLEOne t)
    (mins : 4 ≤ (minima t).card) (maxs : 4 ≤ (maxima t).card)
    (four : (maxima t).card = 4 ∨ (minima t).card = 4) : OrdinaryFourAtMarkedCut P x := by
  rcases four with top | bottom
  · obtain ⟨_, _, listed, matched⟩ := geometry t size top mins connected clean tall
    exact ordinary_of_matched_model small weak rigid first missing path connected (bank listed) matched
  · letI : DecidableEq tᵒᵈ := inferInstanceAs (DecidableEq t)
    letI : Nonempty t := Fintype.card_pos_iff.mp (by omega)
    have dualMax : maxima tᵒᵈ = (show Finset tᵒᵈ from minima t) := by
      ext p
      change p ∈ maxima tᵒᵈ ↔ OrderDual.ofDual p ∈ minima t
      rw [@mem_maxima tᵒᵈ, @mem_minima t]
      rfl
    have dualMin : minima tᵒᵈ = (show Finset tᵒᵈ from maxima t) := by
      ext p
      change p ∈ minima tᵒᵈ ↔ OrderDual.ofDual p ∈ maxima t
      rw [@mem_minima tᵒᵈ, @mem_maxima t]
      rfl
    have dualClean : NoBeat tᵒᵈ := fun y =>
      ⟨(clean (OrderDual.ofDual y)).2, (clean (OrderDual.ofDual y)).1⟩
    have dualTall : ¬ HeightLEOne tᵒᵈ := fun shallow => tall (fun _ _ _ ab bc => shallow bc ab)
    obtain ⟨_, _, listed, order, direct | reverse⟩ := geometry tᵒᵈ size
      ((congrArg Finset.card dualMax).trans bottom) ((congrArg Finset.card dualMin).symm ▸ maxs)
      (connected_dual connected) dualClean dualTall
    · obtain ⟨labels⟩ := direct
      let relabeled : (CategoryOrder order)ᵒᵈ ≃o t := labels.dual
      exact ordinary_of_matched_model small weak rigid first missing path connected
        (bank listed) ⟨order, Or.inr ⟨relabeled⟩⟩
    · obtain ⟨labels⟩ := reverse
      let relabeled : CategoryOrder order ≃o t := labels.dual
      exact ordinary_of_matched_model small weak rigid first missing path connected
        (bank listed) ⟨order, Or.inl ⟨relabeled⟩⟩

#print axioms DispositionBank.append
#print axioms ordinary_of_matched_model
#print axioms ordinary_of_first_loss_of_banks

end FiniteTopology.R865OriginalElevenRoofFour
