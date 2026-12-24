module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixPositiveShape

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

def upperLinkGeometryCheck (r : Rows) (p : Fin 13) (l u k : Nat) : Bool :=
  let below := (List.range 13).filter (fun x => strict r x p)
  let above := (List.range 13).filter (fun x => strict r p x)
  rowMarkedIrreducible r p &&
    (((Finset.univ : Finset (Fin 13)).filter fun (x : Fin 13) => strict r x p = true).card == l) &&
    (((Finset.univ : Finset (Fin 13)).filter fun (x : Fin 13) => strict r p x = true).card == u) &&
    (((Finset.univ : Finset (Fin 13)).filter (outsiderPredicate r p)).card == k) &&
    !greedyBeatContraction r 13 below && greedyBeatContraction r 13 above

def UpperLinkGeometry (M : MarkedOrder.{0}) (l u k : Nat) : Prop :=
  NoSameColorBeat (fun z : M.Point => z = M.mark) ∧
    Nat.card {z : M.Point // z < M.mark} = l ∧
    Nat.card {z : M.Point // M.mark < z} = u ∧
    Nat.card {z : M.Point // ¬ z ≤ M.mark ∧ ¬ M.mark ≤ z} = k ∧
    ¬ ContractibleSpace (WithUpperSet {z : M.Point // z < M.mark}) ∧
    ContractibleSpace (WithUpperSet {z : M.Point // M.mark < z})

theorem upperLinkGeometryCheck_sound {r : Rows} (order : StrictOrder 13 r)
    {p : Fin 13} {l u k : Nat} (checked : upperLinkGeometryCheck r p l u k = true) :
    UpperLinkGeometry (ofRows order p) l u k := by
  obtain ⟨⟨⟨⟨⟨irreducible,lowerSize⟩,upperSize⟩,outsideSize⟩,lower⟩,upper⟩ := by
    simpa only [upperLinkGeometryCheck,Bool.and_eq_true] using checked
  have asCard (predicate : Fin 13 → Prop) [DecidablePred predicate] :
      Nat.card {x : Fin 13 // predicate x} =
        ((Finset.univ : Finset (Fin 13)).filter predicate).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have linked (test : Nat → Bool) (predicate : Fin 13 → Prop)
      (relation : ∀ x : Fin 13, test x.val = true ↔ predicate x) :
      greedyBeatContraction r 13 ((List.range 13).filter test) = true ↔
        @ContractibleSpace (WithUpperSet {x : Fin 13 // predicate x})
          (@Topology.upperSet _ (@Subtype.partialOrder _ order.toPartialOrder predicate).toPreorder) := by
    have length : ((List.range 13).filter test).length ≤ 13 + 1 := by
      have bound := List.length_filter_le test (List.range 13)
      simp only [List.length_range] at bound
      omega
    have replay := greedyBeatContraction_iff order (List.nodup_range.filter test)
      (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) length
    exact replay.trans (activeContractible_full_filter_iff order test predicate relation)
  have lo := linked (fun x => strict r x p) (fun x => strict r x p = true) (fun _ => Iff.rfl)
  have hi := linked (fun x => strict r p x) (fun x => strict r p x = true) (fun _ => Iff.rfl)
  refine ⟨rowMarkedIrreducible_sound order p irreducible,?_,?_,?_,?_,hi.mp upper⟩
  · exact (asCard (fun x => strict r x p = true)).trans (beq_iff_eq.mp lowerSize)
  · exact (asCard (fun x => strict r p x = true)).trans (beq_iff_eq.mp upperSize)
  · exact (asCard (outsiderPredicate r p)).trans (beq_iff_eq.mp outsideSize)
  · intro contraction
    have contractionCheck := lo.mpr contraction
    simp [contractionCheck] at lower

#print axioms upperLinkGeometryCheck_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide