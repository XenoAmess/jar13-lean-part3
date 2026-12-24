module

public import FiniteTopologyLSMarkedAtlasOneStep
public import FiniteTopologyLSMarkedWeakInsertionReverse

@[expose] public section


namespace FiniteTopology.MarkedOrder

open Topology

/-- A marked order isomorphism carries both endpoints and their labels. -/
theorem HasAtlasProfile.of_markedIso {M N : MarkedOrder.{0}}
    [Finite M.Point] [Finite N.Point] (iso : M.Point ≃o N.Point)
    (marked : iso M.mark = N.mark)
    {a i b j : Nat} (profile : HasAtlasProfile M a i b j) :
    HasAtlasProfile N a i b j := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  letI : Fintype N.Point := Fintype.ofFinite _
  letI : DecidableEq M.Point := Classical.decEq _
  letI : DecidableEq N.Point := Classical.decEq _
  obtain ⟨changed,_,connected,profiles⟩ := profile
  exact ⟨changed,inferInstance,(orderComponentCount_congr iso).symm.trans connected,
    profiles.of_orderIso iso marked⟩

/-- Every checked commuting beat insertion inherits the old marked profile. -/
theorem hasAtlasProfile_of_markedBeatInsertion {n : Nat} {row : Rows}
    (old : StrictOrder n row) (mark : Fin n) {desc : DownUpDescriptor}
    (listed : desc ∈ markedBeatInsertionDescriptors row mark)
    {a i b j : Nat} (profile : HasAtlasProfile (ofRows old mark) a i b j) :
    ∃ order : StrictOrder (n+1) (appendDownUp n row desc),
      HasAtlasProfile (ofRows order mark.castSucc) a i b j := by
  classical
  obtain ⟨order,dom,away,beat⟩ := markedBeatInsertionDescriptors_constructs old mark listed
  let M := ofRows order mark.castSucc
  let y : M.Point := Fin.last n
  have stays : M.mark ≠ y := Fin.castSucc_ne_last _
  let N := erase M y stays
  letI : Finite M.Point := inferInstanceAs (Finite (Fin (n+1)))
  letI : Finite N.Point := inferInstanceAs (Finite {q : M.Point // q ≠ y})
  letI : Finite (ofRows old mark).Point := inferInstanceAs (Finite (Fin n))
  have other : (show M.Point from dom.castSucc) ≠ M.mark :=
    fun same => away (Fin.castSucc_injective n same)
  have path : Reduction M N := .step M N y dom.castSucc stays other beat (.done N)
  let labels : (ofRows old mark).Point ≃o N.Point := appendDownUpDeleteLastOrderIso old order
  have marked : labels (ofRows old mark).mark = N.mark := by apply Subtype.ext; rfl
  obtain ⟨changed,_,connected,profiles⟩ := profile.of_markedIso labels marked
  refine ⟨order,changed,inferInstance,(path.components_eq inferInstance).trans connected,?_⟩
  exact (path.weakDeletionProfiles_iff 2 2 a i 2 2 b j inferInstance).mpr profiles

#print axioms HasAtlasProfile.of_markedIso
#print axioms hasAtlasProfile_of_markedBeatInsertion

end FiniteTopology.MarkedOrder