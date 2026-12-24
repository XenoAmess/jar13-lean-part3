module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive

@[expose] public section

/-! Check that the displayed positive models lie in the same marked geometric domain. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

def rowLE (r : Rows) (x y : Fin 13) : Prop :=
  x = y ∨ strict r x y = true

instance (r : Rows) : DecidableRel (rowLE r) :=
  fun _ _ => by unfold rowLE; infer_instance

def rowBeatPair (r : Rows) (x y : Fin 13) : Bool :=
  (strict r x y && (List.finRange 13).all fun z => !strict r x z || y == z || strict r y z) ||
    (strict r y x && (List.finRange 13).all fun z => !strict r z x || z == y || strict r z y)

def rowMarkedIrreducible (r : Rows) (m : Fin 13) : Bool :=
  (List.finRange 13).all fun x => (List.finRange 13).all fun y =>
    x == m || y == m || !rowBeatPair r x y

theorem rowMarkedIrreducible_sound {r : Rows} (order : StrictOrder 13 r) (m : Fin 13)
    (checked : rowMarkedIrreducible r m = true) :
    NoSameColorBeat (fun z : CategoryOrder order => z = (show CategoryOrder order from m)) := by
  apply (noSameColorBeat_mark_iff (show CategoryOrder order from m)).mpr
  intro x y awayX awayY beat
  let i : Fin 13 := x
  let j : Fin 13 := y
  have pair := List.all_eq_true.mp
    (List.all_eq_true.mp checked i (List.mem_finRange i)) j (List.mem_finRange j)
  have found : rowBeatPair r i j = true := by
    rcases beat with ⟨edge,least⟩ | ⟨edge,greatest⟩
    · apply Bool.or_eq_true_iff.mpr
      refine Or.inl (Bool.and_eq_true_iff.mpr ⟨edge, List.all_eq_true.mpr ?_⟩)
      intro k _
      by_cases hk : strict r i k = true
      · have bound : rowLE r j k := least k hk
        simpa [hk,rowLE] using bound
      · simp [hk]
    · apply Bool.or_eq_true_iff.mpr
      refine Or.inr (Bool.and_eq_true_iff.mpr ⟨edge, List.all_eq_true.mpr ?_⟩)
      intro k _
      by_cases hk : strict r k i = true
      · have bound : rowLE r k j := greatest k hk
        simpa [hk,rowLE] using bound
      · simp [hk]
  have ni : i ≠ m := awayX
  have nj : j ≠ m := awayY
  simp [ni,nj,found] at pair


def outsiderPredicate (r : Rows) (m x : Fin 13) : Prop :=
  ¬ rowLE r x m ∧ ¬ rowLE r m x

instance (r : Rows) (m x : Fin 13) : Decidable (outsiderPredicate r m x) := by
  unfold outsiderPredicate
  infer_instance

def upperFiveGeometryCheck (r : Rows) : Bool :=
  let below := (List.range 13).filter (fun x => strict r x 6)
  let above := (List.range 13).filter (fun x => strict r 6 x)
  rowMarkedIrreducible r 6 &&
    (((Finset.univ : Finset (Fin 13)).filter fun (x : Fin 13) => strict r x 6 = true).card == 6) &&
    (((Finset.univ : Finset (Fin 13)).filter fun (x : Fin 13) => strict r 6 x = true).card == 5) &&
    (((Finset.univ : Finset (Fin 13)).filter (outsiderPredicate r 6)).card == 1) &&
    !greedyBeatContraction r 13 below && greedyBeatContraction r 13 above

def InUpperFiveGeometry (M : MarkedOrder.{0}) : Prop :=
  NoSameColorBeat (fun z : M.Point => z = M.mark) ∧
    Nat.card {z : M.Point // z < M.mark} = 6 ∧
    Nat.card {z : M.Point // M.mark < z} = 5 ∧
    Nat.card {z : M.Point // ¬ z ≤ M.mark ∧ ¬ M.mark ≤ z} = 1 ∧
    ¬ ContractibleSpace (WithUpperSet {z : M.Point // z < M.mark}) ∧
    ContractibleSpace (WithUpperSet {z : M.Point // M.mark < z})

theorem upperFiveGeometryCheck_sound {r : Rows} (order : StrictOrder 13 r)
    (checked : upperFiveGeometryCheck r = true) :
    InUpperFiveGeometry (ofRows order (6 : Fin 13)) := by
  obtain ⟨⟨⟨⟨⟨irr,lowerSize⟩,upperSize⟩,outsideSize⟩,lower⟩,upper⟩ := by
    simpa only [upperFiveGeometryCheck,Bool.and_eq_true] using checked
  have asCard (predicate : Fin 13 → Prop) [DecidablePred predicate] :
      Nat.card {x : Fin 13 // predicate x} =
        ((Finset.univ : Finset (Fin 13)).filter predicate).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have contractible (test : Nat → Bool) (predicate : Fin 13 → Prop)
      (relation : ∀ x : Fin 13, test x.val = true ↔ predicate x) :
      greedyBeatContraction r 13 ((List.range 13).filter test) = true ↔
        @ContractibleSpace (WithUpperSet {x : Fin 13 // predicate x})
          (@Topology.upperSet _ (@Subtype.partialOrder _ order.toPartialOrder predicate).toPreorder) := by
    have aux := greedyBeatContraction_iff order (List.nodup_range.filter test)
      (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
      (show ((List.range 13).filter test).length ≤ 13 + 1 from by
        have bound := List.length_filter_le test (List.range 13)
        simp only [List.length_range] at bound
        omega)
    exact aux.trans (activeContractible_full_filter_iff order test predicate relation)
  have lo := contractible (fun x => strict r x 6) (fun x => strict r x 6 = true) (fun _ => Iff.rfl)
  have hi := contractible (fun x => strict r 6 x) (fun x => strict r 6 x = true) (fun _ => Iff.rfl)
  refine ⟨rowMarkedIrreducible_sound order (6 : Fin 13) irr,?_,?_,?_,?_,hi.mp upper⟩
  · exact (asCard (fun x => strict r x 6 = true)).trans (beq_iff_eq.mp lowerSize)
  · exact (asCard (fun x => strict r 6 x = true)).trans (beq_iff_eq.mp upperSize)
  · exact (asCard (outsiderPredicate r 6)).trans (beq_iff_eq.mp outsideSize)
  · intro contraction
    have contractionCheck := lo.mpr contraction
    simp [contractionCheck] at lower

#print axioms rowMarkedIrreducible_sound
#print axioms upperFiveGeometryCheck_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
