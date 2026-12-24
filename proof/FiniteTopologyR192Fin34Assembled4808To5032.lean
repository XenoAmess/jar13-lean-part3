module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192IndexedAttachmentPart0Gate4808To4936
public import FiniteTopologyR192IndexedAttachmentPart0Gate4936To5032
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows000To002
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows002To004
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows004To008
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows008To012
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows012To016
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows016To020
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows020To024
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows024To028
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows028To032
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows032To036
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows036To040
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows040To044
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows044To048
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows048To052
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows052To056
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows056To060
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows060To064
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows064To068
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows068To072
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows072To076
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows076To080
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows080To084

import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem original_checked_part0_window_4808_4936 :
    ((first.drop 4808).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_4808_4936]
  have row000 : indexedFinalGate [3096, 4072, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_000
  have row001 : indexedFinalGate [3608, 4072, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_001
  have row002 : indexedFinalGate [3608, 4072, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_002
  have row003 : indexedFinalGate [3608, 4072, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_003
  have row004 : indexedFinalGate [3608, 4072, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_004
  have row005 : indexedFinalGate [3608, 4072, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_005
  have row006 : indexedFinalGate [3864, 4072, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_006
  have row007 : indexedFinalGate [3864, 4072, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_007
  have row008 : indexedFinalGate [3864, 4072, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_008
  have row009 : indexedFinalGate [3864, 4072, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_009
  have row010 : indexedFinalGate [3864, 4072, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_010
  have row011 : indexedFinalGate [3864, 4072, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_011
  have row012 : indexedFinalGate [3864, 4072, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_012
  have row013 : indexedFinalGate [3864, 4072, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_013
  have row014 : indexedFinalGate [3864, 4072, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_014
  have row015 : indexedFinalGate [3864, 4072, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_015
  have row016 : indexedFinalGate [3864, 4072, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_016
  have row017 : indexedFinalGate [3864, 4072, 4080, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_017
  have row018 : indexedFinalGate [3864, 4072, 4080, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_018
  have row019 : indexedFinalGate [3864, 4072, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_019
  have row020 : indexedFinalGate [3992, 4072, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_020
  have row021 : indexedFinalGate [3992, 4072, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_021
  have row022 : indexedFinalGate [3992, 4072, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_022
  have row023 : indexedFinalGate [3992, 4072, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_023
  have row024 : indexedFinalGate [3992, 4072, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_024
  have row025 : indexedFinalGate [3992, 4072, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_025
  have row026 : indexedFinalGate [3992, 4072, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_026
  have row027 : indexedFinalGate [3992, 4072, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_027
  have row028 : indexedFinalGate [3992, 4072, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_028
  have row029 : indexedFinalGate [3992, 4072, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_029
  have row030 : indexedFinalGate [3992, 4072, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_030
  have row031 : indexedFinalGate [3992, 4072, 4080, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_031
  have row032 : indexedFinalGate [3992, 4072, 4080, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_032
  have row033 : indexedFinalGate [3992, 4072, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_033
  have row034 : indexedFinalGate [3992, 4072, 4080, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_034
  have row035 : indexedFinalGate [3992, 4072, 4080, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_035
  have row036 : indexedFinalGate [3992, 4072, 4080, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_036
  have row037 : indexedFinalGate [3992, 4072, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_037
  have row038 : indexedFinalGate [3992, 4072, 4080, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_038
  have row039 : indexedFinalGate [3992, 4072, 4080, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_039
  have row040 : indexedFinalGate [3992, 4072, 4080, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_040
  have row041 : indexedFinalGate [3992, 4072, 4080, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_041
  simp only [residualRowsPart0Window4808, List.all_cons, List.all_nil,
    row000, row001, row002, row003, row004, row005, row006, row007, row008, row009, row010, row011, row012, row013, row014, row015, row016, row017, row018, row019, row020, row021, row022, row023, row024, row025, row026, row027, row028, row029, row030, row031, row032, row033, row034, row035, row036, row037, row038, row039, row040, row041, Bool.true_and]

#print axioms original_checked_part0_window_4808_4936

theorem original_checked_part0_window_4936_5032 :
    ((first.drop 4936).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_4936_5032]
  have row042 : indexedFinalGate [3992, 4072, 4080, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_042
  have row043 : indexedFinalGate [3992, 4072, 4080, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_043
  have row044 : indexedFinalGate [4056, 4072, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_044
  have row045 : indexedFinalGate [4056, 4072, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_045
  have row046 : indexedFinalGate [4056, 4072, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_046
  have row047 : indexedFinalGate [4056, 4072, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_047
  have row048 : indexedFinalGate [4056, 4072, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_048
  have row049 : indexedFinalGate [4056, 4072, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_049
  have row050 : indexedFinalGate [4056, 4072, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_050
  have row051 : indexedFinalGate [4056, 4072, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_051
  have row052 : indexedFinalGate [4056, 4072, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_052
  have row053 : indexedFinalGate [4056, 4072, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_053
  have row054 : indexedFinalGate [4056, 4072, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_054
  have row055 : indexedFinalGate [4056, 4072, 4080, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_055
  have row056 : indexedFinalGate [4056, 4072, 4080, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_056
  have row057 : indexedFinalGate [4056, 4072, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_057
  have row058 : indexedFinalGate [4056, 4072, 4080, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_058
  have row059 : indexedFinalGate [4056, 4072, 4080, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_059
  have row060 : indexedFinalGate [4056, 4072, 4080, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_060
  have row061 : indexedFinalGate [4056, 4072, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_061
  have row062 : indexedFinalGate [4056, 4072, 4080, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_062
  have row063 : indexedFinalGate [4056, 4072, 4080, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_063
  have row064 : indexedFinalGate [4056, 4072, 4080, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_064
  have row065 : indexedFinalGate [4056, 4072, 4080, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_065
  have row066 : indexedFinalGate [4056, 4072, 4080, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_066
  have row067 : indexedFinalGate [4056, 4072, 4080, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_067
  have row068 : indexedFinalGate [4056, 4072, 4080, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_068
  have row069 : indexedFinalGate [4056, 4072, 4080, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_069
  have row070 : indexedFinalGate [4056, 4072, 4080, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_070
  have row071 : indexedFinalGate [4056, 4072, 4080, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_071
  have row072 : indexedFinalGate [4056, 4072, 4080, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_072
  have row073 : indexedFinalGate [4056, 4072, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_073
  have row074 : indexedFinalGate [4056, 4072, 4080, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_074
  have row075 : indexedFinalGate [4056, 4072, 4080, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_075
  have row076 : indexedFinalGate [4056, 4072, 4080, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_076
  have row077 : indexedFinalGate [4056, 4072, 4080, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_077
  have row078 : indexedFinalGate [4056, 4072, 4080, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_078
  have row079 : indexedFinalGate [4056, 4072, 4080, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_079
  have row080 : indexedFinalGate [4056, 4072, 4080, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_080
  have row081 : indexedFinalGate [4056, 4072, 4080, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_081
  have row082 : indexedFinalGate [4056, 4072, 4080, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_082
  have row083 : indexedFinalGate [4056, 4072, 4080, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_083
  simp only [residualRowsPart0Window4936, List.all_cons, List.all_nil,
    row042, row043, row044, row045, row046, row047, row048, row049, row050, row051, row052, row053, row054, row055, row056, row057, row058, row059, row060, row061, row062, row063, row064, row065, row066, row067, row068, row069, row070, row071, row072, row073, row074, row075, row076, row077, row078, row079, row080, row081, row082, row083, Bool.true_and]

#print axioms original_checked_part0_window_4936_5032

theorem original_checked_part0_window_4808_5032 :
    ((first.drop 4808).take 224).all coveredCached = true := by
  have after : (((first.drop 4808).drop 128).take 96).all coveredCached = true := by
    simpa only [List.drop_drop, show (4808 + 128 : Nat) = 4936 by rfl] using
      original_checked_part0_window_4936_5032
  have joined := all_take_add (first.drop 4808) coveredCached (first := 128) (width := 96)
    original_checked_part0_window_4808_4936 after
  simpa only [show (128 + 96 : Nat) = 224 by rfl] using joined

#print axioms original_checked_part0_window_4808_5032

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
