module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock001Check01Roster
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock001Check01Relabels

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock001

open Order13LowRanksCell0124

theorem witnessesPart04_checked : witnessesPart04.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart04_checked

theorem witnessesPart05_checked : witnessesPart05.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart05_checked

theorem upperPart00_checked : upperPart00.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  have certified : checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨routePatchInputs, beq_iff_eq.mpr routePatchRoster⟩,
      routePatchChecked⟩
  change (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets routePatchRecord && true) = true
  simp only [certified, Bool.true_and]

#print axioms upperPart00_checked

end Order13LowRanksCell0124.UpperBlock001

end FiniteTopology
