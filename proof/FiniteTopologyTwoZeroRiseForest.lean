module

public import FiniteTopologyTwoZeroRiseSuspend
public import FiniteTopologyLSWeakDeletionHighTargetHasseForest
import all FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ContinuousMap SimpleGraph
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
theorem EdgeExact.forest (ok : EdgeExact Q)
    (flat : ∀ x y z : Q, x < y → y < z → False) :
    (hasse Q).IsAcyclic := by
  classical
  have separated {x y : Q} (xy : x ⋖ y) : (hasse Q).IsBridge s(x,y) := by
    let v (i j : Q) : ZMod 2 := if i = x ∧ j = y then 1 else 0
    let w := strictEdge v (fun i j k ij jk => (flat i j k ij jk).elim)
    obtain ⟨f,hf⟩ := ok w
    have onEq {i j : Q} (ij : i < j) : v i j = f i + f j := by
      simpa only [w,strictEdge,ite_eq_right ij.ne] using hf _ _ ij.le
    have distinct : f x ≠ f y := by
      intro eq
      have hit := onEq xy.lt
      rw [eq,BinaryTwoCocycle.extension_binary_add_self] at hit
      simp [v] at hit
    refine isBridge_of_potential (G := hasse Q) (.inl xy) f distinct ?_
    have outside {i j : Q} (ij : i < j) (avoid : s(x,y) ≠ s(i,j)) : f i = f j := by
      have miss : ¬ (i = x ∧ j = y) := by
        rintro ⟨rfl,rfl⟩
        exact avoid rfl
      have eq := onEq ij
      simp only [v,ite_eq_right miss] at eq
      have e := congrArg (fun t : ZMod 2 => t + f j) eq
      simpa only [zero_add,add_assoc,BinaryTwoCocycle.extension_binary_add_self,add_zero] using e.symm
    intro i j adj avoid
    rcases adj with ij|ji
    · exact outside ij.lt avoid
    exact (outside ji.lt (by simpa only [Sym2.eq_swap] using avoid)).symm
  intro x path cyc
  have step : path.edges ≠ [] := by
    intro e
    apply cyc.ne_nil
    simpa using e
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ step
  induction e using Sym2.inductionOn with
  | _ p q =>
    rcases path.adj_of_mem_edges he with pq|qp
    · have edge : s(p,q) ∈ (hasse Q).edgeSet := .inl pq
      exact (isBridge_iff_forall_cycle_notMem edge).mp (separated pq) path cyc he
    have edge : s(q,p) ∈ (hasse Q).edgeSet := .inl qp
    exact (isBridge_iff_forall_cycle_notMem edge).mp (separated qp) path cyc
      (by simpa only [Sym2.eq_swap] using he)

/-- Nonminimal points have at most one strict successor. Raising them
to maxima gives a retraction onto a poset of height at most one. -/
def NoFork (Q : Type u) [PartialOrder Q] : Prop :=
  ∀ i j k : Q, ¬ IsMin i → i < j → i < k → j = k

theorem EdgeExact.contract [Finite Q] (ok : EdgeExact Q) (fork : NoFork Q)
    (base : Q) (paths : ∀ z : Q, (comparabilitySetoid Q).r z base) :
    ContractibleSpace (WithLowerSet Q) := by
  classical
  let R := {z : Q // IsMin z ∨ IsMax z}
  have chooseMax (i : Q) : ∃ z : R, i ≤ z.val ∧ ((IsMin i ∨ IsMax i) → i = z.val) := by
    by_cases live : IsMin i ∨ IsMax i
    · exact ⟨⟨i,live⟩,le_rfl,fun _ => rfl⟩
    obtain ⟨u,hu⟩ := (Set.toFinite (Ici i)).exists_maximal ⟨i,le_rfl⟩
    have iu : i ≤ u := hu.prop
    have top : IsMax u := fun _ h => hu.le_of_ge (iu.trans h) h
    exact ⟨⟨u,.inr top⟩,iu,fun g => (live g).elim⟩
  choose r up stay using chooseMax
  let j : R →o Q := ⟨Subtype.val,fun _ _ e => e⟩
  let f : Q →o R := ⟨r,by
    intro x y xy
    rcases xy.eq_or_lt with rfl|lt
    · exact le_rfl
    rcases (up x).eq_or_lt with e|s
    · exact (show (r x).val ≤ (r y).val from e.ge.trans (xy.trans (up y)))
    have n : ¬ IsMin x := fun m => s.ne (stay x (.inl m))
    exact (show (r x).val ≤ (r y).val from (fork x _ y n s lt).le.trans (up y))⟩
  have good := ok.retract f j (fun z => Subtype.ext (stay z.val z.property).symm)
  have flat (x y z : R) (xy : x < y) (yz : y < z) : False :=
    y.property.elim (fun m => m.not_lt (show x.val < y.val from xy))
      (fun m => m.not_lt (show y.val < z.val from yz))
  have drag := hasseForest_map_nullhomotopic base paths (good.forest flat) j
  have start := lowerSet_homotopic_of_pointwise_le (OrderHom.id : Q →o Q) (j.comp f) up
  have finish := (Homotopic.refl (WithLowerSet.map f)).hcomp drag
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨WithLowerSet.toLowerSet base, by
    simpa only [WithLowerSet.map_id] using! start.trans finish⟩

#print axioms EdgeExact.forest
#print axioms EdgeExact.contract
end FiniteTopology.TwoZeroRise
