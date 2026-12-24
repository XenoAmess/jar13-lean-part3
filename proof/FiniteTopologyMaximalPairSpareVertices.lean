module

public import FiniteTopologyMaximalPairSmallHull
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon

@[expose] public section

namespace FiniteTopology.MaximalLowerHull
open Topology Set ObstructionStructure
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {P : Type u} [PartialOrder P] [Fintype P] {x : P}

theorem two_below {p q : P} (hp : IsMax p) (hq : IsMax q) (ne : p ≠ q)
    (paths : (comparabilitySetoid P).r q p)
    (tight : ¬ HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1)) :
    ∃ d e, d ≠ e ∧ d < p ∧ d < q ∧ e < p ∧ e < q := by
  have lower : ∃ z, z ≤ p ∧ z ≤ q := by
    by_contra! missing
    exact tight (hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair hp hq ne
      (isCategoricalOpen_pair_union_of_disjoint_lower paths missing))
  obtain ⟨d,dp,dq⟩ := lower
  have other : ∃ e, e ≤ p ∧ e ≤ q ∧ ¬ e ≤ d := by
    by_contra! greatest
    exact tight (hasCategoricalOpenCover_one_fewer_than_maxima_of_pair hp hq ne
      (contractible_pair_union_of_greatest_common_lower dp dq greatest))
  obtain ⟨e,ep,eq,ed⟩ := other
  have pq : ¬ p ≤ q := fun le => ne (le_antisymm le (hp le))
  have qp : ¬ q ≤ p := fun le => ne (le_antisymm (hq le) le)
  exact ⟨d,e,fun h => ed h.ge,lt_of_le_not_ge dp (fun h => pq (h.trans dq)),
    lt_of_le_not_ge dq (fun h => qp (h.trans dp)),lt_of_le_not_ge ep (fun h => pq (h.trans eq)),
    lt_of_le_not_ge eq (fun h => qp (h.trans ep))⟩

omit [Fintype P] in
theorem ambient_max {p : {y : P // x < y}} (hp : IsMax p) : IsMax p.val :=
  fun z pz => hp (b := ⟨z,lt_of_lt_of_le p.property pz⟩) pz

theorem spare_bound {a b : {p : P // x < p}} (ha : IsMax a) (hb : IsMax b) (ne : a ≠ b)
    (upper : ContractibleSpace (WithUpperSet {p : P // x < p}))
    (tight : ¬ HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1))
    {A : Set (WithLowerSet {p : P // p ≠ x})}
    (cat : IsCategoricalOpen A)
    (all : ∀ p : {y : P // x < y}, IsMax p →
      WithLowerSet.toLowerSet (⟨p.val,p.property.ne.symm⟩ : {y : P // y ≠ x}) ∈ A) :
    ∃ S : Finset P, (∀ z, z ∈ S ↔ ¬ IsMax z ∧ ¬ x ≤ z) ∧
      S.card + (maxima P).card + 6 ≤ Fintype.card P := by
  classical
  have hit (p q : {y : P // x < y}) (hp : IsMax p) (hq : IsMax q) (pq : p ≠ q) :
      x ∈ hull ({p.val,q.val} : Set P) :=
    forced_pair (ambient_max hp) (ambient_max hq) (fun h => pq (Subtype.ext h))
      p.property.ne.symm q.property.ne.symm tight cat (all p hp) (all q hq)
  obtain ⟨u,v,hu,hv,uv,_,many⟩ := five_common ha hb ne upper hit
  let R := Finset.univ \ maxima P
  let S := R.filter fun z => ¬ x ≤ z
  have mem (z : P) : z ∈ S ↔ ¬ IsMax z ∧ ¬ x ≤ z := by
    simp [S,R,mem_maxima]
  let f : Common u v → P := fun z => z.val.val
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  let T := Finset.univ.image f
  have large : 5 ≤ T.card := by
    rw [Nat.card_eq_fintype_card] at many
    simpa only [T,Finset.card_image_of_injective _ inj,Finset.card_univ] using many
  have props (z : P) (hz : z ∈ T) : ¬ IsMax z ∧ x < z := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨fun top => uv (Subtype.ext (le_antisymm ?_ ?_)),p.val.property⟩
    · exact le_trans (top (show f p ≤ u.val from p.property.1)) p.property.2
    · exact le_trans (top (show f p ≤ v.val from p.property.2)) p.property.1
  have outside : x ∉ T := fun h => lt_irrefl _ (props x h).2
  have disj : Disjoint S (insert x T) := by
    apply Finset.disjoint_left.mpr
    intro z zs zt
    apply ((mem z).mp zs).2
    rcases Finset.mem_insert.mp zt with rfl | zt
    · exact le_rfl
    · exact (props z zt).2.le
  have sub : S ∪ insert x T ⊆ R := by
    intro z hz
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,fun maximal => ?_⟩
    have top := mem_maxima.mp maximal
    rcases Finset.mem_union.mp hz with zs | zt
    · exact ((mem z).mp zs).1 top
    rcases Finset.mem_insert.mp zt with h | zt
    · exact (show IsMax x from h ▸ top).not_lt a.property
    · exact (props z zt).1 top
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,Finset.card_insert_of_notMem outside] at bound
  have count : R.card + (maxima P).card = Fintype.card P := by
    rw [← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  exact ⟨S,mem,by omega⟩

#print axioms two_below
#print axioms ambient_max
#print axioms spare_bound
end FiniteTopology.MaximalLowerHull
