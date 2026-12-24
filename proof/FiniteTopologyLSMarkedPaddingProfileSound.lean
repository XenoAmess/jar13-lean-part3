module

public import FiniteTopologyLSMarkedPaddingCatalogue

public section

namespace FiniteTopology.MarkedOrder

open Topology

universe u

private noncomputable def oldLabels_of_appendDownUp {n : Nat} {row : Rows} {desc : DownUpDescriptor}
    (old : StrictOrder n row) (full : StrictOrder (n+1) (appendDownUp n row desc)) :
    CategoryOrder old ≃o {z : CategoryOrder full // z ≠ (show CategoryOrder full from Fin.last n)} := by
  let embedding (x : CategoryOrder old) :
      {z : CategoryOrder full // z ≠ (show CategoryOrder full from Fin.last n)} :=
    ⟨(show Fin n from x).castSucc, Fin.castSucc_ne_last _⟩
  refine ⟨Equiv.ofBijective embedding ⟨?_,?_⟩,?_⟩
  · intro x y equal
    exact Fin.castSucc_injective n (congrArg Subtype.val equal)
  · intro y
    obtain ⟨x,equal⟩ := Fin.exists_castSucc_eq.mpr y.property
    exact ⟨x,Subtype.ext equal⟩
  · intro x y
    change ((show Fin n from x).castSucc = (show Fin n from y).castSucc ∨
      strict (appendDownUp n row desc) (show Fin n from x).castSucc (show Fin n from y).castSucc = true) ↔
      (x = y ∨ strict row (show Fin n from x) (show Fin n from y) = true)
    rw [appendDownUp_old_old]
    exact or_congr ⟨fun h => Fin.castSucc_injective n h,congrArg (fun i : Fin n => i.castSucc)⟩ Iff.rfl

/-- A marked order isomorphism between finite orders transports both exact profiles. -/
private theorem profileOfFiniteOrderIso {M N : MarkedOrder.{u}} [Finite M.Point] [Finite N.Point]
    (e : M.Point ≃o N.Point) (marked : e M.mark = N.mark)
    {w s a j v t b k : Nat} (source : WeakDeletionProfiles M w s a j v t b k) :
    WeakDeletionProfiles N w s a j v t b k := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  letI : Fintype N.Point := Fintype.ofFinite _
  exact WeakDeletionProfiles.of_orderIso e marked source

/-- Every generated expansion preserves the endpoint profiles and the
number of comparability components, with the original marked label. -/
theorem markedPaddingRows_sound {base extra : Nat} {seed row : Rows}
    (seedOrder : StrictOrder base seed) (mark : Fin base)
    (inside : row ∈ markedPaddingRows seed mark extra) :
    ∃ full : StrictOrder (base+extra) row,
      ∀ w s a j v t b k,
        (WeakDeletionProfiles (ofRows full (retainedLabel mark extra)) w s a j v t b k ↔
          WeakDeletionProfiles (ofRows seedOrder mark) w s a j v t b k) ∧
        orderComponentCount (CategoryOrder full) = orderComponentCount (CategoryOrder seedOrder) := by
  induction extra generalizing row with
  | zero =>
    have equal : row = seed := by simpa [markedPaddingRows] using inside
    subst row
    exact ⟨seedOrder,fun _ _ _ _ _ _ _ _ => ⟨Iff.rfl,rfl⟩⟩
  | succ extra ih =>
    obtain ⟨old,listed,desc,allowed,rfl⟩ := mem_markedPaddingRows_succ.mp inside
    obtain ⟨current,profile⟩ := ih listed
    let x := retainedLabel mark extra
    obtain ⟨full,d,away,beat⟩ := markedBeatInsertionDescriptors_constructs current x allowed
    let expanded := ofRows full (retainedLabel mark (extra+1))
    let extraPoint : expanded.Point := Fin.last (base+extra)
    let dom : expanded.Point := d.castSucc
    have retains : expanded.mark ≠ extraPoint := Fin.castSucc_ne_last x
    have different : dom ≠ expanded.mark := fun equal => away (Fin.castSucc_injective _ equal)
    let cut := expanded.erase extraPoint retains
    have reduction : Reduction expanded cut :=
      .step expanded cut extraPoint dom retains different beat (.done cut)
    let labels : CategoryOrder current ≃o cut.Point := oldLabels_of_appendDownUp current full
    have fixed : labels (show CategoryOrder current from x) = cut.mark := rfl
    letI : Finite (ofRows current x).Point := inferInstanceAs (Finite (Fin (base+extra)))
    letI : Finite expanded.Point := inferInstanceAs (Finite (Fin (base+extra+1)))
    letI : Finite cut.Point := inferInstanceAs (Finite {z : expanded.Point // z ≠ extraPoint})
    refine ⟨full,fun w s a j v t b k => ?_⟩
    obtain ⟨oldProfiles,oldComponents⟩ := profile w s a j v t b k
    have viaCut : WeakDeletionProfiles cut w s a j v t b k ↔
        WeakDeletionProfiles (ofRows current x) w s a j v t b k := by
      constructor
      · exact profileOfFiniteOrderIso labels.symm
          ((congrArg labels.symm fixed).symm.trans (labels.symm_apply_apply _))
      · exact profileOfFiniteOrderIso labels fixed
    exact ⟨(reduction.weakDeletionProfiles_iff w s a j v t b k inferInstance).trans
        (viaCut.trans oldProfiles),
      (reduction.components_eq inferInstance).trans ((orderComponentCount_congr labels).symm.trans oldComponents)⟩

#print axioms markedPaddingRows_sound

end FiniteTopology.MarkedOrder
