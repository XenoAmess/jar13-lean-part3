module

public import FiniteTopologyThreeMaximalSliceCoverage
public import FiniteTopologyR865OriginalElevenRoofIndexedFirstCovers
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open Topology MaximalCensusReferee ObstructionStructure R865OriginalElevenRoofFour
open R865OriginalElevenRoofCovers ThirteenActualElevenFourRoofResidualsClosed
open ThirteenRoofOrientation
universe u

private theorem connected_dual {Q : Type u} [Preorder Q] [Nonempty Q]
    (connected : orderComponentCount Q = 1) : orderComponentCount Qᵒᵈ = 1 := by
  let start : Q := Classical.arbitrary Q
  apply orderComponentCount_eq_one_of_connected (OrderDual.toDual start)
  intro x
  have path := (orderComponentCount_eq_one_iff_connected start).mp connected (OrderDual.ofDual x)
  exact path.lift OrderDual.toDual (fun _ _ edge => edge.symm)



/-- A model and its orientation may depend on the observed row. -/
def Routed (r : Rows) : Prop :=
  ∀ h : StrictOrder 11 r, ∃ m : Rows, ModelDisposition.{u} m ∧
    TallRoofRelabeling.matches (n := 11) m (CategoryOrder h)

theorem cover_bank_disposed {entries : List (Nat × Rows)} (bank : FirstCoverBank entries) :
    DispositionBank.{u} entries :=
  fun h => .firstCover (bank h)

theorem routed_self {r : Rows} (proof : ModelDisposition.{u} r) : Routed.{u} r :=
  fun h => ⟨r,proof,h,Or.inl ⟨OrderIso.refl _⟩⟩

theorem routed_checked {link : TallRoofRelabeling}
    (checked : link.check 11 = true) (proof : ModelDisposition.{u} link.model) :
    Routed.{u} link.observed :=
  fun h => ⟨link.model, proof, link.sound checked h⟩

theorem routed_old {rows models : List Rows} {links : List TallRoofRelabeling}
    (checked : roofRelabelingCheck 11 rows models links = true)
    (bank : ∀ m ∈ models, ModelDisposition.{u} m)
    {r : Rows} (listed : r ∈ rows) : Routed.{u} r := by
  intro h
  obtain ⟨m,mem,matched⟩ := roofRelabeling_sound checked listed h
  exact ⟨m, bank m mem, matched⟩

theorem matched_of_slices {Q : Type u} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    (size : Fintype.card Q = 11) (top : (maxima Q).card = 3)
    (conn : orderComponentCount Q = 1) (clean : NoBeat Q) (tall : ¬ HeightLEOne Q)
    {roster : List Rows}
    (listed : ∃ s ∈ roster, ∃ h : StrictOrder 8 s, Nonempty (CategoryOrder h ≃o Base Q))
    (checked : ∀ s ∈ roster, Slice s Routed.{u}) :
    ∃ m, ModelDisposition.{u} m ∧ TallRoofRelabeling.matches (n := 11) m Q := by
  obtain ⟨r,route,h,⟨labels⟩⟩ := covers_by_slices size top conn clean tall listed checked
  obtain ⟨m,proof,matched⟩ := route h
  exact ⟨m,proof,TallRoofRelabeling.matches_trans matched labels⟩

theorem ordinary_of_routed_slices {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (connected : orderComponentCount t = 1)
    (size : Fintype.card t = 11) (clean : NoBeat t) (tall : ¬ HeightLEOne t)
    {roster : List Rows}
    (side : ((maxima t).card = 3 ∧
       ∃ s ∈ roster, ∃ h : StrictOrder 8 s, Nonempty (CategoryOrder h ≃o Base t)) ∨
       ((minima t).card = 3 ∧
       ∃ s ∈ roster, ∃ h : StrictOrder 8 s, Nonempty (CategoryOrder h ≃o Base tᵒᵈ)))
    (checked : ∀ s ∈ roster, Slice s Routed.{u}) : OrdinaryFourAtMarkedCut P x := by
  rcases side with ⟨top,listed⟩ | ⟨bottom,listed⟩
  · obtain ⟨m,proof,matched⟩ := matched_of_slices size top connected clean tall listed checked
    exact ordinary_of_matched_model small weak rigid first missing path connected proof matched
  · let _ : Nontrivial t := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have dualMax : maxima tᵒᵈ = (show Finset tᵒᵈ from minima t) := by
      ext p
      change p ∈ maxima tᵒᵈ ↔ OrderDual.ofDual p ∈ minima t
      rw [@mem_maxima tᵒᵈ, @mem_minima t]
      rfl
    have dualClean : NoBeat tᵒᵈ := fun y =>
      ⟨(clean (OrderDual.ofDual y)).2, (clean (OrderDual.ofDual y)).1⟩
    have dualTall : ¬ HeightLEOne tᵒᵈ := fun shallow => tall (fun _ _ _ ab bc => shallow bc ab)
    obtain ⟨m,proof,h,direct | reverse⟩ :=
      matched_of_slices (Q := tᵒᵈ) size ((congrArg Finset.card dualMax).trans bottom)
        (connected_dual connected) dualClean dualTall listed checked
    · obtain ⟨labels⟩ := direct
      exact ordinary_of_matched_model small weak rigid first missing path connected proof
        ⟨h,Or.inr ⟨labels.dual⟩⟩
    · obtain ⟨labels⟩ := reverse
      exact ordinary_of_matched_model small weak rigid first missing path connected proof
        ⟨h,Or.inl ⟨labels.dual⟩⟩

#print axioms cover_bank_disposed
#print axioms routed_self
#print axioms routed_checked
#print axioms routed_old
#print axioms matched_of_slices
#print axioms ordinary_of_routed_slices
end FiniteTopology.ExposedUpBeats
