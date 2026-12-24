module

public import FiniteTopologyLSWeakDeletionFirstMixedCocycleColouring

@[expose] public section

namespace FiniteTopology.R865FirstLossMixedThreeRoofPilot
open FiniteTopology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000


/-- The tree of branch labels and blocker indices recorded by the narrow codec. -/
inductive ColourTree (m : Nat)
  | leaf (index : Nat)
  | pivot (facet : Fin m) (whenBlue whenRed : ColourTree m)

def ColourForcesClause {m : Nat} (clauses : Array (List (Fin m)))
    (blue red : List (Fin m)) : Prop :=
  ∀ colour : Fin m → Bool,
    (∀ i ∈ blue, colour i = false) → (∀ i ∈ red, colour i = true) →
    ∃ index : Nat, ∃ clause : List (Fin m), clauses[index]? = some clause ∧
      ∃ paint : Bool, ∀ i ∈ clause, colour i = paint

def ColourTree.check {m : Nat} (clauses : Array (List (Fin m)))
    (blue red : List (Fin m)) : ColourTree m → Bool
  | .leaf index =>
      match clauses[index]? with
      | none => false
      | some clause => clause.all blue.contains || clause.all red.contains
  | .pivot facet left right =>
      left.check clauses (facet::blue) red && right.check clauses blue (facet::red)

theorem colour_tree_join {m : Nat} {clauses : Array (List (Fin m))}
    {blue red : List (Fin m)} (facet : Fin m)
    (left : ColourForcesClause clauses (facet::blue) red)
    (right : ColourForcesClause clauses blue (facet::red)) :
    ColourForcesClause clauses blue red := by
  intro colour hasBlue hasRed
  cases paint : colour facet
  · apply left colour ?_ hasRed
    intro i member
    rcases List.mem_cons.mp member with rfl | prev
    · exact paint
    · exact hasBlue i prev
  · apply right colour hasBlue
    intro i member
    rcases List.mem_cons.mp member with rfl | prev
    · exact paint
    · exact hasRed i prev

theorem ColourTree.check_sound {m : Nat} {clauses : Array (List (Fin m))}
    (tree : ColourTree m) (blue red : List (Fin m))
    (checked : tree.check clauses blue red = true) :
    ColourForcesClause clauses blue red := by
  induction tree generalizing blue red with
  | leaf index =>
    intro colour hasBlue hasRed
    cases found : clauses[index]? with
    | none => simp [ColourTree.check,found] at checked
    | some clause =>
      have valid : (clause.all blue.contains || clause.all red.contains) = true := by
        simpa only [ColourTree.check,found] using checked
      rcases Bool.or_eq_true_iff.mp valid with one | two
      · exact ⟨index,clause,found,false,
          fun i inside => hasBlue i (List.contains_iff_mem.mp (List.all_eq_true.mp one i inside))⟩
      · exact ⟨index,clause,found,true,
          fun i inside => hasRed i (List.contains_iff_mem.mp (List.all_eq_true.mp two i inside))⟩
  | pivot facet left right ihLeft ihRight =>
    obtain ⟨checkedLeft, checkedRight⟩ := Bool.and_eq_true_iff.mp checked
    exact colour_tree_join facet (ihLeft _ _ checkedLeft) (ihRight _ _ checkedRight)

theorem original_denial_of_monochromatic_clause {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (cert : PackedFirstMixedCocycleCertificate n)
    (facetsOK : firstCoverFacetsCheck n r cert.facets = true)
    (each : cert.blockers.toList.all (FirstCoverCocycleBlocker.check ord cert.facets) = true)
    (force : ColourForcesClause (cert.blockers.map
      (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length)) [] []) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder ord) := by
  letI : PartialOrder (Fin n) := ord.toPartialOrder
  rintro ⟨colour, edges, triangles⟩
  let encode (j : Fin 2) : Bool := j.val == 1
  let decode (paint : Bool) : Fin 2 := if paint then 1 else 0
  have inverse (j : Fin 2) : decode (encode j) = j := by
    fin_cases j <;> decide
  let colourCode (i : Fin cert.facets.length) : Bool :=
    encode (colour (firstCoverFacet ord facetsOK i.isLt))
  obtain ⟨index, clause, found, paint, mono⟩ :=
    force colourCode (by simp) (by simp)
  rw [Array.getElem?_map] at found
  cases hit : cert.blockers[index]? with
  | none => simp [hit] at found
  | some entry =>
    have asClause : PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length entry = clause := by
      simpa [hit] using found
    have member : entry ∈ cert.blockers.toList := Array.mem_def.mp (Array.mem_of_getElem? hit)
    have evidence := List.all_eq_true.mp each entry member
    have painted : ∀ {i : Nat} (bound : i < cert.facets.length), entry.support.testBit i = true →
        colour (firstCoverFacet ord facetsOK bound) = decode paint := by
      intro i bound includes
      have inList : (⟨i,bound⟩ : Fin cert.facets.length) ∈ clause :=
        asClause ▸ List.mem_filter.mpr ⟨List.mem_finRange _,includes⟩
      simpa only [colourCode, inverse] using congrArg decode (mono ⟨i,bound⟩ inList)
    cases entry with
    | edge w => exact FirstCoverEdgeBlocker.obstructs_colour ord facetsOK evidence colour edges (decode paint) @painted
    | triangle w => exact FirstCoverTriangleBlocker.obstructs_colour ord facetsOK evidence colour triangles (decode paint) @painted

#print axioms ColourTree.check_sound
#print axioms original_denial_of_monochromatic_clause

end FiniteTopology.R865FirstLossMixedThreeRoofPilot
