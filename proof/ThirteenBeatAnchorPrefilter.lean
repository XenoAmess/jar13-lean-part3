module

public import ThirteenBeatAnchorInterference

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology

def upperWitness (r : Rows) (p d : Fin 12) : Prop :=
  strict r p d = true ∧ ∀ z : Fin 12, strict r p z = true → d = z ∨ strict r d z = true

def lowerWitness (r : Rows) (p d : Fin 12) : Prop :=
  strict r d p = true ∧ ∀ z : Fin 12, strict r z p = true → z = d ∨ strict r z d = true

instance (r : Rows) (p d : Fin 12) : Decidable (upperWitness r p d) := by
  unfold upperWitness
  infer_instance

instance (r : Rows) (p d : Fin 12) : Decidable (lowerWitness r p d) := by
  unfold lowerWitness
  infer_instance

def witnessPairs (w : Fin 12 → Fin 12 → Bool) : List (Fin 12 × Fin 12) :=
  ((List.finRange 12).product (List.finRange 12)).filter fun z => w z.1 z.2

def upPairs (r : Rows) : List (Fin 12 × Fin 12) := witnessPairs (fun p d => decide (upperWitness r p d))
def downPairs (r : Rows) : List (Fin 12 × Fin 12) := witnessPairs (fun p d => decide (lowerWitness r p d))

def labelLe (r : Rows) (p q : Fin 12) : Bool := (p == q) || strict r p q

def blockedByIncidence (mask : Nat) (z : Fin 12 × Fin 12) : Bool :=
  mask.testBit z.1 && !(mask.testBit z.2)

def permittedInsertion (r : Rows) (mark : Fin 12) (d : DownUpDescriptor) : Bool :=
  let ups := (upPairs r).filter fun x => x.2 != mark
  let downs := (downPairs r).filter fun x => x.2 != mark
  if d.below.testBit mark then
    ups.all (fun x => labelLe r x.1 mark && !(labelLe r x.2 mark)) &&
      downs.all (blockedByIncidence d.above)
  else
    downs.all (fun x => labelLe r mark x.1 && !(labelLe r mark x.2)) &&
      ups.all (blockedByIncidence d.below)

private theorem upperWitness_transfers {P : Type*} [PartialOrder P] {t : P}
    {r : Rows} (ord : StrictOrder 12 r) (e : CategoryOrder ord ≃o {p : P // p ≠ t})
    {p d : Fin 12} (h : upperWitness r p d) :
    e p < e d ∧ ∀ z, e p < z → e d ≤ z := by
  refine ⟨e.strictMono h.1,?_⟩
  intro z hZ
  let i : Fin 12 := e.symm z
  have named : e (show CategoryOrder ord from i) = z := e.apply_symm_apply z
  have comparison : (show CategoryOrder ord from p) < (show CategoryOrder ord from i) :=
    e.lt_iff_lt.mp (named.symm ▸ hZ)
  have rhs : (show CategoryOrder ord from d) ≤ (show CategoryOrder ord from i) := h.2 i comparison
  exact named ▸ e.monotone rhs

private theorem lowerWitness_transfers {P : Type*} [PartialOrder P] {t : P}
    {r : Rows} (ord : StrictOrder 12 r) (e : CategoryOrder ord ≃o {p : P // p ≠ t})
    {p d : Fin 12} (h : lowerWitness r p d) :
    e d < e p ∧ ∀ z, z < e p → z ≤ e d := by
  refine ⟨e.strictMono h.1,?_⟩
  intro z hZ
  let i : Fin 12 := e.symm z
  have named : e (show CategoryOrder ord from i) = z := e.apply_symm_apply z
  have comparison : (show CategoryOrder ord from i) < (show CategoryOrder ord from p) :=
    e.lt_iff_lt.mp (named.symm ▸ hZ)
  have rhs : (show CategoryOrder ord from i) ≤ (show CategoryOrder ord from d) := h.2 i comparison
  exact named ▸ e.monotone rhs

theorem encoded_insertion_passes_interference_filter
    {P : Type*} [PartialOrder P] {t : P} {r : Rows}
    {ord : StrictOrder 12 r} {e : CategoryOrder ord ≃o {p : P // p ≠ t}}
    (pin : PinnedDownUp ord t e) (mark : Fin 12)
    (notBeat : ¬ (UpBeat (e mark).val ∨ DownBeat (e mark).val))
    (irred : NoSameColorBeat (fun p => (e mark).val = p))
    (anchor : BeatDominatedBy t (e mark).val) :
    permittedInsertion r mark pin.descriptor = true := by
  classical
  have comp : NoSameColorBeat (fun p => p = (e mark).val) := by
    apply (noSameColorBeat_mark_iff (e mark).val).mpr
    intro y d yNe dNe blocked
    exact irred y d (propext ⟨fun yHit => (yNe yHit.symm).elim,fun dHit => (dNe dHit.symm).elim⟩) blocked
  have decodes (a b : Fin 12) : labelLe r a b = true ↔ (e a).val ≤ (e b).val := by
    simp only [labelLe,Bool.or_eq_true,beq_iff_eq]
    exact e.le_iff_le.symm
  have upInfo (z : Fin 12 × Fin 12) (chosen : z ∈ (upPairs r).filter fun x => x.2 != mark) :
      (e z.1) < (e z.2) ∧ (∀ w, e z.1 < w → e z.2 ≤ w) ∧ (e z.2).val ≠ (e mark).val := by
    obtain ⟨inside,away⟩ := List.mem_filter.mp chosen
    have witness := of_decide_eq_true (List.mem_filter.mp inside).2
    have order := upperWitness_transfers ord e witness
    have distinct : z.2 ≠ mark := bne_iff_ne.mp away
    exact ⟨order.1,order.2,fun eq => distinct (e.injective (Subtype.ext eq))⟩
  have downInfo (z : Fin 12 × Fin 12) (chosen : z ∈ (downPairs r).filter fun x => x.2 != mark) :
      (e z.2) < (e z.1) ∧ (∀ w, w < e z.1 → w ≤ e z.2) ∧ (e z.2).val ≠ (e mark).val := by
    obtain ⟨inside,away⟩ := List.mem_filter.mp chosen
    have witness := of_decide_eq_true (List.mem_filter.mp inside).2
    have order := lowerWitness_transfers ord e witness
    have distinct : z.2 ≠ mark := bne_iff_ne.mp away
    exact ⟨order.1,order.2,fun eq => distinct (e.injective (Subtype.ext eq))⟩
  rcases anchor with ⟨below,least⟩ | ⟨above,greatest⟩
  · have orientation : pin.descriptor.below.testBit mark = false :=
      Bool.eq_false_iff.mpr fun edge => below.not_ge (pin.below_iff mark |>.mp edge).le
    unfold permittedInsertion
    simp only [orientation,Bool.false_eq_true,↓reduceIte]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro z selected
      obtain ⟨relative,optimal,away⟩ := downInfo z selected
      obtain ⟨mandatory,forbidden⟩ :=
        downward_extension_rules_out_old_lower_anchors notBeat comp below least (e z.1) (e z.2) away relative optimal
      exact Bool.and_eq_true_iff.mpr ⟨(decodes mark z.1).mpr mandatory,
        by rw [Bool.eq_false_iff.mpr (fun h => forbidden ((decodes mark z.2).mp h))]; rfl⟩
    · apply List.all_eq_true.mpr
      intro z selected
      obtain ⟨relative,optimal,away⟩ := upInfo z selected
      obtain ⟨mandatory,forbidden⟩ := prevents_old_upper_beat notBeat comp (e z.1) (e z.2) away relative optimal
      exact Bool.and_eq_true_iff.mpr ⟨(pin.below_iff z.1).mpr mandatory,
        by rw [Bool.eq_false_iff.mpr (fun h => forbidden ((pin.below_iff z.2).mp h).le)]; rfl⟩
  · have orientation := (pin.below_iff mark).mpr above
    unfold permittedInsertion
    simp only [orientation,↓reduceIte]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro z selected
      obtain ⟨relative,optimal,away⟩ := upInfo z selected
      obtain ⟨mandatory,forbidden⟩ :=
        upward_extension_rules_out_old_upper_anchors notBeat comp above greatest (e z.1) (e z.2) away relative optimal
      exact Bool.and_eq_true_iff.mpr ⟨(decodes z.1 mark).mpr mandatory,
        by rw [Bool.eq_false_iff.mpr (fun h => forbidden ((decodes z.2 mark).mp h))]; rfl⟩
    · apply List.all_eq_true.mpr
      intro z selected
      obtain ⟨relative,optimal,away⟩ := downInfo z selected
      obtain ⟨mandatory,forbidden⟩ := prevents_old_lower_beat notBeat comp (e z.1) (e z.2) away relative optimal
      exact Bool.and_eq_true_iff.mpr ⟨(pin.above_iff z.1).mpr mandatory,
        by rw [Bool.eq_false_iff.mpr (fun h => forbidden ((pin.above_iff z.2).mp h).le)]; rfl⟩

#print axioms encoded_insertion_passes_interference_filter

end ThirteenNoBeatLayout.OneBeatCore
