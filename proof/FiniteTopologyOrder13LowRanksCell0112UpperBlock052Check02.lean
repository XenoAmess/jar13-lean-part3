module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock052Check02Roster
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock052Check02Relabels

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock052

open Order13LowRanksCell0112

theorem witnessesPart08_checked : witnessesPart08.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart08_checked

theorem witnessesPart09_checked : witnessesPart09.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart09_checked

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  have certified : checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨routePatchInputs, beq_iff_eq.mpr routePatchRoster⟩,
      routePatchChecked⟩
  change (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord && true) = true
  simp only [certified, Bool.true_and]

#print axioms upperPart00_checked

end Order13LowRanksCell0112.UpperBlock052

end FiniteTopology
