module

public import FiniteTopologyLSRigidElevenCorePaddingDenials
public import FiniteTopologyR865FourRoofExceptionalOrdinary
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour

open Topology ObstructionStructure RigidElevenPaddingDenials ThirteenExceptionalTenCoreMarkCheck
universe u

/-- The original residual witness route, supplied per independently checked
padding bank. Recorded source keys may be excluded by an existing first-cover
denial or identified with one of the two genuine ordinary-four witnesses. -/
theorem markedResidual_of_checked_source_keys (bank : PaddingBank) (denials : List DenialModel)
    (screen : bank.marks.all (DenialModel.keys denials ++ ExceptionalOrdinary.sourceKeys).contains = true)
    {row : Rows} (listed : row ∈ bank.seeds.toList) : MarkedResidualExcludesOtherOrdinary.{u} row := by
  intro P _ _ _ x small weak rigid first missing t path order names
  have seed : row ∈ seedRows [bank] := by simpa only [seedRows, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using listed
  obtain ⟨m, raw, present, source, label, fixed⟩ :=
    source_model [bank] small weak rigid first missing path seed order names
  have member : (m+1, raw) ∈ bank.marks := by
    simpa only [markedRows, List.flatMap_cons, List.flatMap_nil, List.append_nil] using present
  have hit := List.all_eq_true.mp screen (m+1, raw) member
  rcases List.mem_append.mp (List.contains_iff_mem.mp hit) with denied | exceptional
  · exact False.elim (DenialModel.forbids denials denied source
      (first.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr label 1))))
  · exact ⟨ExceptionalOrdinary.ordinary_of_source_key exceptional source label fixed,
           ExceptionalOrdinary.dual_ordinary_of_source_key exceptional source label fixed⟩

#print axioms markedResidual_of_checked_source_keys

end FiniteTopology.R865OriginalElevenRoofFour
