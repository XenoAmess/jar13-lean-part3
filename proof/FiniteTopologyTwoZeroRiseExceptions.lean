module

public import FiniteTopologyTwoZeroRiseSlide

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure ContinuousMap StarCover
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable {c i u v : Q}

/-- Two exceptions suffice when the other common points move
below one side point. No hypothesis on the sizes of the layers. -/
theorem PairTest.two_exceptions [Finite Q] (h : PairTest a b)
    (outside : ∀ z : Q, ¬ z ≤ c → z = a ∨ z = b)
    (ia : i ≤ a) (ic : i ≤ c)
    (uA : u ≤ a) (uB : u ≤ b) (vA : v ≤ a) (vB : v ≤ b)
    (simple : ∀ z : Q, z ≤ a → z ≤ b → IsMin z)
    (except : ∀ z : Q, z ≤ a → z ≤ b → z = u ∨ z = v ∨ z ≤ i) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision Q)) 2 := by
  classical
  have under (z : Q) (zb : z < b) : z ≤ c := by
    by_contra miss
    rcases outside z miss with e|e
    · exact h.am.not_lt (e ▸ zb)
    exact zb.ne e
  let S : Set Q := {z | z ≤ i ∧ z ≤ b}
  have low (z : Q) (hz : z ∈ S) : z ≤ i ∧ z ≤ b ∧ IsMin z :=
    ⟨hz.1,hz.2,simple z (hz.1.trans ia) hz.2⟩
  let m : ↥(Iio b) → Meet c b := fun z =>
    ⟨z.val,under _ z.property,(show z.val < b from z.property).le⟩
  let p : ↥(Iio b) := ⟨u,h.swap.strict uB uA⟩
  have paths (z : S) : (comparabilitySetoid (Meet c b)).r
      ⟨z.val,(low _ z.property).1.trans ic,(low _ z.property).2.1⟩ (m p) := by
    have za := (low _ z.property).1.trans ia
    have zb := (low _ z.property).2.1
    let q : ↥(Iio b) := ⟨z.val,h.swap.strict zb za⟩
    have w := h.swap.join (p := q) (q := p) za uA
    exact w.lift m (fun _ _ e => e.imp (fun k => k) (fun k => k))
  have right := tent_slide h.am h.bm h.ab ia ic low (m p) paths
  let f (z : Q) := if z = a then u else v
  have fa : f a = u := ite_eq_left rfl
  have fb : f b = v := ite_eq_right h.ab.symm
  have other (z : Q) (miss : ¬ Near c z) : z = a ∨ z = b :=
    outside z (fun e => miss (.inr e))
  apply split_cover (cone_faces c) right f
  · intro z hz
    rcases other z hz with e|e
    · rw [e,fa]
      exact .inr (under u (h.swap.strict uB uA))
    rw [e,fb]
    exact .inr (under v (h.swap.strict vB vA))
  · intro z hz
    exact (other z hz).imp_right Or.inl
  intro z hz y w hy hw
  have separate (ha : Claim {p | Near c p} f z a) (hb : Claim {p | Near c p} f z b) : False := by
    have za : z ≤ a := ha.2.1.elim (fun e => h.am e) id
    have zb : z ≤ b := hb.2.1.elim (fun e => h.bm e) id
    rcases except z za zb with e|e|e
    · exact ha.2.2 (fa.trans e.symm)
    · exact hb.2.2 (fb.trans e.symm)
    exact hz (.inr (.inr ⟨e,zb⟩))
  rcases other y hy.1 with e|e <;> rcases other w hw.1 with g|g
  · exact e.trans g.symm
  · exact (separate (e ▸ hy) (g ▸ hw)).elim
  · exact (separate (g ▸ hw) (e ▸ hy)).elim
  exact e.trans g.symm

#print axioms PairTest.two_exceptions
end FiniteTopology.TwoZeroRise
