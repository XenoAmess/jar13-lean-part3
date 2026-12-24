module

public import FiniteTopologyModernSevenSameIntermediate1

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- A checked relabeling supports the usual order-isomorphism transport. -/
noncomputable def checkedLabeling {n : Nat} {r q : Rows}
    (a : StrictOrder n r) (b : StrictOrder n q)
    (label : Fin n → Fin n) (injective : Function.Injective label)
    (agrees : ∀ p t : Fin n, strict r p t = strict q (label p) (label t)) :
    CategoryOrder a ≃o CategoryOrder b := by
  let e := Equiv.ofBijective label ⟨injective,Finite.surjective_of_injective injective⟩
  refine ⟨e, fun {p t} => ?_⟩
  let u : Fin n := p
  let v : Fin n := t
  change (e u = e v ∨ strict q (label u) (label v) = true) ↔
    (u = v ∨ strict r u v = true)
  rw [e.apply_eq_iff_eq, agrees u v]

/-- A survivor covered by fewer than seven categorical opens is incompatible
with the actual target coordinates of the same-ordinary-seven label. -/
theorem reject_low_survivor {r q : Rows} {mark : Fin 12}
    (ord : StrictOrder 12 r) (survivor : StrictOrder 11 q)
    (same : ∀ a b : Fin 11, strict q a b = strict r (mark.succAbove a) (mark.succAbove b))
    {d : Nat} (low : d < 7) (cover : HasCategoricalOpenCover
      (WithLowerSet (CategoryOrder survivor)) d) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  classical
  intro actual
  let removed := chosenLabelDeleteIso ord survivor mark same
  obtain ⟨_,fin,_,endpoints⟩ := actual
  letI : Finite ((ofRows ord mark).Point) := fin
  letI := Fintype.ofFinite ((ofRows ord mark).Point)
  have profile := endpoints.holds.2.2.of_orderIso removed
  exact profile.1.2 d low cover

/-- The endpoint at depth one must admit a two-chart first-subdivision cover. -/
theorem reject_deep_survivor {r q : Rows} {mark : Fin 12}
    (ord : StrictOrder 12 r) (survivor : StrictOrder 11 q)
    (same : ∀ a b : Fin 11, strict q a b = strict r (mark.succAbove a) (mark.succAbove b))
    (noFirst : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision (CategoryOrder survivor) 1)) 2) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  classical
  intro actual
  let removed := chosenLabelDeleteIso ord survivor mark same
  obtain ⟨_,fin,_,endpoints⟩ := actual
  letI : Finite ((ofRows ord mark).Point) := fin
  letI := Fintype.ofFinite ((ofRows ord mark).Point)
  have profile := endpoints.holds.2.2.of_orderIso removed
  have first := Nat.find_spec profile.2.2.1.1
  have depth : Nat.find profile.2.2.1.1 = 1 := profile.2.2.2
  rw [depth] at first
  exact noFirst first.1

/-- A source covered at subdivision one cannot have stable depth two. -/
theorem reject_shallow_source {r : Rows} {mark : Fin 12}
    (ord : StrictOrder 12 r) (first : HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  classical
  intro actual
  obtain ⟨_,fin,_,endpoints⟩ := actual
  letI : Finite ((ofRows ord mark).Point) := fin
  letI := Fintype.ofFinite ((ofRows ord mark).Point)
  exact firstCoverDenied_of_stable_depth_two endpoints.holds.2.1 first

#print axioms checkedLabeling
#print axioms reject_low_survivor
#print axioms reject_deep_survivor
#print axioms reject_shallow_source

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame