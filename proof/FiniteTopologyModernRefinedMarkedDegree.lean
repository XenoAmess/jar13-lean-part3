module

public import FiniteTopologyRefinedMarkedDegree

@[expose] public section
namespace FiniteTopology

/-- Compress the mark-aware profile to a scalar invariant for finite separation checks. -/
def markedDegreeFingerprint {n : Nat} (rows : Rows) (mark : Fin n) : Nat :=
  ((refinedMarkedDegreeProfile rows mark).map (fun (d, a, b) =>
    (d + 1) * (b + 1)^2 + (a + 1)^3 * (b + 3))).sum % 2305843009213693951

/-- A marked order isomorphism gives identical scalar fingerprints. -/
theorem markedDegreeFingerprint_eq_of_iso {n : Nat} {r s : Rows}
    (left : StrictOrder n r) (right : StrictOrder n s) {x y : Fin n}
    (e : @OrderIso (Fin n) (Fin n) left.toPartialOrder.toLE right.toPartialOrder.toLE)
    (marked : e x = y) : markedDegreeFingerprint r x = markedDegreeFingerprint s y := by
  have equivalent := (markedIsoCheck_iff_orderIso left right).mpr ⟨e, marked⟩
  obtain ⟨rename, fixed, relation⟩ := (markedIsoCheck_iff left right).mp equivalent
  have profiles := refinedMarkedDegreeProfile_perm (e := rename) fixed relation
  unfold markedDegreeFingerprint
  rw [(profiles.map _).sum_eq]

#print axioms refinedMarkedDegreeProfile_perm
#print axioms markedDegreeFingerprint_eq_of_iso

end FiniteTopology
