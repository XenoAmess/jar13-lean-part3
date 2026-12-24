module

public import FiniteTopologyR865FourRoofPendingLookupRows13
public import FiniteTopologyR865ElevenRoofFourOriginalMarkedResidualSemantics
public import ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedAssembly
open RoutedIndex RigidElevenPaddingDenials ThirteenExceptionalTenCoreMarkCheck
open ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20

def Valid (b : PaddingBank) : Prop :=
  ∀ {row : Rows}, row ∈ b.seeds.toList → MarkedResidualExcludesOtherOrdinary.{u} row

/-- Exact ordered transport of a whole bank needs no pairwise search. -/
theorem of_exact_keys (b : PaddingBank) (ds : List DenialModel)
    (keys : DenialModel.keys ds = b.marks) : Valid.{u} b := by
  intro row listed
  refine markedResidual_of_checked_source_keys b ds ?_ listed
  refine List.all_eq_true.mpr ?_
  intro item hit
  apply List.contains_iff_mem.mpr
  exact List.mem_append_left _ (keys.symm ▸ hit)

/-- The two genuine ordinary-four models may occur in the middle of a bank. -/
theorem with_exceptions (b : PaddingBank) (ds : List DenialModel)
    (left right : List (Nat × Rows))
    (keys : DenialModel.keys ds = left ++ right)
    (layout : b.marks = left ++ ExceptionalOrdinary.sourceKeys ++ right) : Valid.{u} b := by
  intro row listed
  refine markedResidual_of_checked_source_keys b ds ?_ listed
  refine List.all_eq_true.mpr ?_
  intro item hit
  apply List.contains_iff_mem.mpr
  rw [keys]
  rw [layout] at hit
  simp only [List.mem_append] at hit ⊢
  rcases hit with (l | e) | r
  · exact Or.inl (Or.inl l)
  · exact Or.inr e
  · exact Or.inl (Or.inr r)

theorem sound (bs : List PaddingBank)
    (layout : FixedRows.Marked.table.rows.map Prod.snd = seedRows bs)
    (valid : ∀ b ∈ bs, Valid.{u} b) : Tree.Sound.{u} FixedRows.Marked.table := by
  apply Tree.sound_of_bank
  intro i row listed
  have h : row ∈ seedRows bs := by
    rw [← layout]
    exact List.mem_map.mpr ⟨(i,row), listed, rfl⟩
  unfold seedRows at h
  obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp h
  exact .markedResidual (valid b hb mem)

def bank20 : PaddingBank :=
  ⟨seeds, rows1, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20.markedRows,
   stages, seedsChecked, rows1Checked⟩

theorem placed20 : (FixedRows.Marked.table.rows.drop 20 |>.take 4).map Prod.snd =
    bank20.seeds.toList := by rfl

theorem count20 : bank20.marks.length = 22 := by rfl

theorem original20 (ds : List DenialModel) (keys : DenialModel.keys ds = bank20.marks) :
    DispositionBank.{u} ((FixedRows.Marked.table.rows.drop 20).take 4) := by
  intro i row listed
  apply ModelDisposition.markedResidual
  apply of_exact_keys bank20 ds keys
  rw [← placed20]
  exact List.mem_map.mpr ⟨(i,row), listed, rfl⟩

#print axioms of_exact_keys
#print axioms with_exceptions
#print axioms sound
#print axioms placed20
#print axioms count20
#print axioms original20
end MarkedAssembly

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
