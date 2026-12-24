module

public import FiniteTopologyUpperTreeSeparation
public import FiniteTopologyUpperTreeTwoMinima

@[expose] public section

namespace FiniteTopology.UpperTree
open Topology ObstructionStructure ChartLifting MaximalLowerHull
universe u
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {P : Type u} [PartialOrder P] {x : P}

theorem rigid_link (clean : NoBeat {p : P // p ≠ x}) :
    ∀ z : Link x, ¬ UpBeat z := by
  rintro z ⟨p,zp,first⟩
  let q : {y : P // y ≠ x} := ⟨z.val,z.property.ne'⟩
  apply (clean q).1
  refine ⟨⟨p.val,p.property.ne'⟩,zp,?_⟩
  intro y qy
  have xy := lt_trans z.property (show z.val < y.val from qy)
  exact first ⟨y.val,xy⟩ qy

variable [Fintype P]

theorem peak_count (off : ¬ IsMax x) :
    Nat.card (Peaks (Link x)) = (affected ({x} : Set P)).card := by
  classical
  let A := affected ({x} : Set P)
  let f : Peaks (Link x) → A := fun p =>
    ⟨p.val.val,mem_affected.mpr ⟨ambient_max p.property,x,rfl,p.val.property.le⟩⟩
  have inj : Function.Injective f := fun a b eq =>
    Subtype.ext (Subtype.ext (congrArg (fun y : A => y.val) eq))
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨top,y,hy,ya⟩ := mem_affected.mp a.property
    have xa := lt_of_le_of_ne ((Set.mem_singleton_iff.mp hy).ge.trans ya)
      (fun eq => off (eq.symm ▸ top))
    exact ⟨⟨⟨a.val,xa⟩,fun _ le => top le⟩,Subtype.ext rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_eq_fintype_card]
  exact Fintype.card_coe A

/-- Here h is the number of affected peaks, k the number of remaining
vertices of the link and c any relative cover size. -/
theorem restrictions {c : Nat} (off : ¬ IsMax x) (nonBeat : ¬ UpBeat x)
    (clean : NoBeat {p : P // p ≠ x})
    (null : ContractibleSpace (WithUpperSet (Link x)))
    (tight : ¬ HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1))
    (cover : RelativeCover ({x} : Set P) c) :
    let h := (affected ({x} : Set P)).card
    let k := Nat.card (Lower (Link x))
    (HeightLEOne (Link x) ∧ k + 1 ≤ h ∧ h + k ≤ k * c + 1) ∨
    (¬ HeightLEOne (Link x) ∧ (4 ≤ k ∨ (k = 3 ∧ h + 1 ≤ c + c))) := by
  dsimp only
  obtain ⟨colour,valid⟩ := colour_exists tight cover
  rw [← peak_count off]
  by_cases height : HeightLEOne (Link x)
  · exact Or.inl ⟨height,tree_counts height null (rigid_link clean)
      (degree_bound valid null height)⟩
  refine Or.inr ⟨height,?_⟩
  by_cases many : 4 ≤ Nat.card (Lower (Link x))
  · exact Or.inl many
  have few : Nat.card (Lower (Link x)) ≤ 3 := by omega
  have noLeast (z : Link x) (all : ∀ u, z ≤ u) : False :=
    nonBeat ⟨z.val,z.property,fun y xy => all ⟨y,xy⟩⟩
  obtain ⟨size,r,s,span,joint⟩ := two_starts null few noLeast height
  exact Or.inr ⟨size,union_bound (colour := colour)
    (fun _ _ ne eq _ za zb => separated valid null few ne eq za zb) span joint⟩

/-- In particular a four-peak link with two colours cannot contain
fewer than three lower vertices. Equality forces a subdivided tree. -/
theorem four_two (off : ¬ IsMax x) (nonBeat : ¬ UpBeat x)
    (clean : NoBeat {p : P // p ≠ x})
    (null : ContractibleSpace (WithUpperSet (Link x)))
    (tight : ¬ HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1))
    (four : (affected ({x} : Set P)).card = 4)
    (cover : RelativeCover ({x} : Set P) 2) :
    (HeightLEOne (Link x) ∧ Nat.card (Lower (Link x)) = 3) ∨
    (¬ HeightLEOne (Link x) ∧ 4 ≤ Nat.card (Lower (Link x))) := by
  rcases restrictions off nonBeat clean null tight cover with
    ⟨tree,low,high⟩ | ⟨tall,cases⟩
  · exact Or.inl ⟨tree,by omega⟩
  · exact Or.inr ⟨tall,by omega⟩

#print axioms rigid_link
#print axioms peak_count
#print axioms restrictions
#print axioms four_two
end FiniteTopology.UpperTree
