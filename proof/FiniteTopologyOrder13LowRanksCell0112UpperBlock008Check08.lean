module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock008Check08Roster
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock008Check08Relabels

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock008

open Order13LowRanksCell0112

theorem witnessesPart32_checked : witnessesPart32.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart32_checked

theorem witnessesPart33_checked : witnessesPart33.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart33_checked

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  have certified : checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨routePatchInputs, beq_iff_eq.mpr routePatchRoster⟩,
      routePatchChecked⟩
  change (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord && true) = true
  simp only [certified, Bool.true_and]

#print axioms upperPart00_checked

end Order13LowRanksCell0112.UpperBlock008

end FiniteTopology
