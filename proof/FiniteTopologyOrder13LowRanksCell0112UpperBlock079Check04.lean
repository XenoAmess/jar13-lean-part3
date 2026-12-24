module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock079Check04Roster
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock079Check04Relabels

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock079

open Order13LowRanksCell0112

theorem witnessesPart16_checked : witnessesPart16.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart16_checked

theorem witnessesPart17_checked : witnessesPart17.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart17_checked

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  have certified : checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨routePatchInputs, beq_iff_eq.mpr routePatchRoster⟩,
      routePatchChecked⟩
  change (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord && true) = true
  simp only [certified, Bool.true_and]

#print axioms upperPart00_checked

end Order13LowRanksCell0112.UpperBlock079

end FiniteTopology
