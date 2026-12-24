module

public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatNormalForm
public import FiniteTopologyDeepEightRelabelIntermediate
import all FiniteTopologyDeepEightRelabelIntermediate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepEightCatalogue DeepEightSeedForms
open private addedVertexComplement from FiniteTopologyDeepEightRelabelIntermediate

/-- Reinsert the omitted vertex after changing the labels on the smaller order. -/
theorem transport_anchored_insertion {n : Nat} {base next : Rows} {d : DownUpDescriptor}
    (source : StrictOrder (n+1) (appendDownUp n base d)) {anchor : Fin n}
    (available : d ∈ beatInsertionDescriptorsAt n base anchor)
    (target : StrictOrder n next)
    (relabel : CategoryOrder (preInsertionOrder source) ≃o CategoryOrder target) :
    ∃ d' ∈ beatInsertionDescriptorsAt n next (relabel anchor),
      ∃ ord : StrictOrder (n+1) (appendDownUp n next d'),
        ∃ back : CategoryOrder ord ≃o CategoryOrder source,
          back (relabel anchor : Fin n).castSucc = anchor.castSucc := by
  let intoOld := relabel.symm.trans (addedVertexComplement source)
  let moved := show CategoryOrder target from relabel anchor
  have matched : (intoOld moved).val = (show CategoryOrder source from anchor.castSucc) := by
    let old : CategoryOrder (preInsertionOrder source) := anchor
    have inverse : relabel.symm moved = old := relabel.symm_apply_apply old
    exact congrArg (fun v : CategoryOrder (preInsertionOrder source) =>
      ((addedVertexComplement source) v).val) inverse
  let restored := encodePinnedDownUp target (show CategoryOrder source from Fin.last n) intoOld
  have dominated := beatInsertionDescriptorsAt_dominated source available
  have listed := restored.mem_beatInsertionDescriptorsAt moved (matched.symm ▸ dominated)
  exact ⟨restored.descriptor,listed,restored.order,restored.iso,(restored.old moved).trans matched⟩

theorem transport_insertion {n : Nat} {base next : Rows} {d : DownUpDescriptor}
    (source : StrictOrder (n+1) (appendDownUp n base d))
    (available : d ∈ beatInsertionDescriptors n base) (target : StrictOrder n next)
    (relabel : CategoryOrder (preInsertionOrder source) ≃o CategoryOrder target) :
    ∃ d' ∈ beatInsertionDescriptors n next, ∃ ord : StrictOrder (n+1) (appendDownUp n next d'),
      Nonempty (CategoryOrder ord ≃o CategoryOrder source) := by
  obtain ⟨anchor,there⟩ := mem_beatInsertionDescriptors_iff_exists_at.mp available
  obtain ⟨d',placed,ord,back,_⟩ := transport_anchored_insertion source there target relabel
  exact ⟨d',mem_beatInsertionDescriptors_iff_exists_at.mpr ⟨relabel anchor,placed⟩,ord,⟨back⟩⟩

def FirstIntermediateRoutes (models : List Rows) : Prop :=
  ∀ r : Nat, 5 ≤ r → r ≤ 7 → ∀ {d}, d ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r) →
    ∀ ord : StrictOrder 11 (appendDownUp 10 (rowsForSeed 7 r) d),
      ∃ row ∈ models, ∃ model : StrictOrder 11 row, Nonempty (CategoryOrder ord ≃o CategoryOrder model)

def SecondIntermediateRoutes (first second : List Rows) : Prop :=
  ∀ {middle : Rows}, middle ∈ first → ∀ {d}, d ∈ beatInsertionDescriptors 11 middle →
    ∀ ord : StrictOrder 12 (appendDownUp 11 middle d),
      ∃ row ∈ second, ∃ model : StrictOrder 12 row, Nonempty (CategoryOrder ord ≃o CategoryOrder model)

/-- The first two insertions may be quotiented as ordinary orders. The mark
    is transported before the last, mark-anchored insertion is tested. -/
theorem three_beat_routed_form {first second : List Rows}
    (firstRoutes : FirstIntermediateRoutes first) (secondRoutes : SecondIntermediateRoutes first second)
    {r : Nat} {a b c : DownUpDescriptor} (floor : 5 ≤ r) (bound : r ≤ 7)
    (aListed : a ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r))
    (bListed : b ∈ beatInsertionDescriptors 11 (appendDownUp 10 (rowsForSeed 7 r) a))
    {w : Fin 12}
    (cListed : c ∈ beatInsertionDescriptorsAt 12
      (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) a) b) w)
    (ord : StrictOrder 13
      (appendDownUp 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) a) b) c)) :
    ∃ row ∈ second, ∃ mark : Fin 12, ∃ d ∈ beatInsertionDescriptorsAt 12 row mark,
      ∃ target : StrictOrder 13 (appendDownUp 12 row d),
        ∃ label : CategoryOrder target ≃o CategoryOrder ord, label mark.castSucc = w.castSucc := by
  let ordTwelve := preInsertionOrder ord
  obtain ⟨mid,firstMember,model11,⟨label11⟩⟩ :=
    firstRoutes r floor bound aListed (preInsertionOrder ordTwelve)
  obtain ⟨newB,bRecognized,expanded,⟨toOriginal⟩⟩ :=
    transport_insertion ordTwelve bListed model11 label11
  obtain ⟨row,secondMember,model12,⟨label12⟩⟩ :=
    secondRoutes firstMember bRecognized expanded
  let composed := toOriginal.symm.trans label12
  obtain ⟨d,cert,target,map,pinned⟩ := transport_anchored_insertion ord cListed model12 composed
  exact ⟨row,secondMember,composed w,d,cert,target,map,pinned⟩

#print axioms transport_anchored_insertion
#print axioms transport_insertion
#print axioms three_beat_routed_form

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

