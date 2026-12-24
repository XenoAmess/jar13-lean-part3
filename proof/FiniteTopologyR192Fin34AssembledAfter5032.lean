module

public import FiniteTopologyR192IndexedAttachmentPart0Gate5672To5704
public import FiniteTopologyR192IndexedAttachmentPart0Gate6120To6152
public import FiniteTopologyR192IndexedAttachmentPart0Gate6184To6280
public import FiniteTopologyR192IndexedAttachmentPart0Gate6312To6440
public import FiniteTopologyR192IndexedAttachmentPart0Gate6440To6536
public import FiniteTopologyR192IndexedAttachmentPart0Gate7400To7528
public import FiniteTopologyR192IndexedAttachmentPart0Gate8584To8616
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows084To088
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows088To092
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows092To096
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows096To100
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows100To104
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows104To108
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows108To112
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows112To116
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows116To120
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows120To124
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows124To128
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows128To132
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows132To136
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows136To140
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows140To144
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows144To148
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows148To152
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows152To156
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows156To160
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows160To164
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows164To168
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows168To172
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows172To176
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows176To180
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows180To184
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows184To188
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows188To192
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows192To196
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows196To200
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows200To204
public import FiniteTopologyR192Fin34CheckedRemainder4808Rows204To205

import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem original_checked_part0_window_5672_5704 :
    ((first.drop 5672).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_5672_5704]
  have row084 : indexedFinalGate [3816, 3896, 4048, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_084
  have row085 : indexedFinalGate [3816, 3896, 4048, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_085
  simp only [residualRowsPart0Window5672, List.all_cons, List.all_nil,
    row084, row085, Bool.true_and]

#print axioms original_checked_part0_window_5672_5704

theorem original_checked_part0_window_6120_6152 :
    ((first.drop 6120).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_6120_6152]
  have row086 : indexedFinalGate [3304, 3864, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_086
  simp only [residualRowsPart0Window6120, List.all_cons, List.all_nil,
    row086, Bool.true_and]

#print axioms original_checked_part0_window_6120_6152

theorem original_checked_part0_window_6184_6280 :
    ((first.drop 6184).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_6184_6280]
  have row087 : indexedFinalGate [3176, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_087
  have row088 : indexedFinalGate [3688, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_088
  have row089 : indexedFinalGate [3688, 3992, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_089
  have row090 : indexedFinalGate [3688, 3992, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_090
  have row091 : indexedFinalGate [3944, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_091
  have row092 : indexedFinalGate [3944, 3992, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_092
  have row093 : indexedFinalGate [3944, 3992, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_093
  have row094 : indexedFinalGate [3944, 3992, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_094
  have row095 : indexedFinalGate [3944, 3992, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_095
  have row096 : indexedFinalGate [3944, 3992, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_096
  have row097 : indexedFinalGate [3944, 3992, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_097
  have row098 : indexedFinalGate [3944, 3992, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_098
  have row099 : indexedFinalGate [3944, 3992, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_099
  have row100 : indexedFinalGate [3944, 3992, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_100
  simp only [residualRowsPart0Window6184, List.all_cons, List.all_nil,
    row087, row088, row089, row090, row091, row092, row093, row094, row095, row096, row097, row098, row099, row100, Bool.true_and]

#print axioms original_checked_part0_window_6184_6280

theorem original_checked_part0_window_6312_6440 :
    ((first.drop 6312).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_6312_6440]
  have row101 : indexedFinalGate [3112, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_101
  have row102 : indexedFinalGate [3624, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_102
  have row103 : indexedFinalGate [3624, 4056, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_103
  have row104 : indexedFinalGate [3624, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_104
  have row105 : indexedFinalGate [3624, 4056, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_105
  have row106 : indexedFinalGate [3624, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_106
  have row107 : indexedFinalGate [3880, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_107
  have row108 : indexedFinalGate [3880, 4056, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_108
  have row109 : indexedFinalGate [3880, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_109
  have row110 : indexedFinalGate [3880, 4056, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_110
  have row111 : indexedFinalGate [3880, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_111
  have row112 : indexedFinalGate [3880, 4056, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_112
  have row113 : indexedFinalGate [3880, 4056, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_113
  have row114 : indexedFinalGate [3880, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_114
  have row115 : indexedFinalGate [3880, 4056, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_115
  have row116 : indexedFinalGate [3880, 4056, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_116
  have row117 : indexedFinalGate [3880, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_117
  have row118 : indexedFinalGate [4008, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_118
  have row119 : indexedFinalGate [4008, 4056, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_119
  have row120 : indexedFinalGate [4008, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_120
  have row121 : indexedFinalGate [4008, 4056, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_121
  have row122 : indexedFinalGate [4008, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_122
  have row123 : indexedFinalGate [4008, 4056, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_123
  have row124 : indexedFinalGate [4008, 4056, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_124
  have row125 : indexedFinalGate [4008, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_125
  have row126 : indexedFinalGate [4008, 4056, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_126
  have row127 : indexedFinalGate [4008, 4056, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_127
  have row128 : indexedFinalGate [4008, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_128
  have row129 : indexedFinalGate [4008, 4056, 4080, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_129
  have row130 : indexedFinalGate [4008, 4056, 4080, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_130
  have row131 : indexedFinalGate [4008, 4056, 4080, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_131
  have row132 : indexedFinalGate [4008, 4056, 4080, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_132
  have row133 : indexedFinalGate [4008, 4056, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_133
  have row134 : indexedFinalGate [4008, 4056, 4080, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_134
  have row135 : indexedFinalGate [4008, 4056, 4080, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_135
  have row136 : indexedFinalGate [4008, 4056, 4080, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_136
  simp only [residualRowsPart0Window6312, List.all_cons, List.all_nil,
    row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125, row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, Bool.true_and]

#print axioms original_checked_part0_window_6312_6440

theorem original_checked_part0_window_6440_6536 :
    ((first.drop 6440).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_6440_6536]
  have row137 : indexedFinalGate [4008, 4056, 4080, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_137
  have row138 : indexedFinalGate [4008, 4056, 4080, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_138
  have row139 : indexedFinalGate [4072, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_139
  have row140 : indexedFinalGate [4072, 4056, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_140
  have row141 : indexedFinalGate [4072, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_141
  have row142 : indexedFinalGate [4072, 4056, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_142
  have row143 : indexedFinalGate [4072, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_143
  have row144 : indexedFinalGate [4072, 4056, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_144
  have row145 : indexedFinalGate [4072, 4056, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_145
  have row146 : indexedFinalGate [4072, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_146
  have row147 : indexedFinalGate [4072, 4056, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_147
  have row148 : indexedFinalGate [4072, 4056, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_148
  have row149 : indexedFinalGate [4072, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_149
  have row150 : indexedFinalGate [4072, 4056, 4080, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_150
  have row151 : indexedFinalGate [4072, 4056, 4080, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_151
  have row152 : indexedFinalGate [4072, 4056, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_152
  have row153 : indexedFinalGate [4072, 4056, 4080, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_153
  have row154 : indexedFinalGate [4072, 4056, 4080, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_154
  have row155 : indexedFinalGate [4072, 4056, 4080, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_155
  have row156 : indexedFinalGate [4072, 4056, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_156
  have row157 : indexedFinalGate [4072, 4056, 4080, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_157
  have row158 : indexedFinalGate [4072, 4056, 4080, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_158
  have row159 : indexedFinalGate [4072, 4056, 4080, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_159
  have row160 : indexedFinalGate [4072, 4056, 4080, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_160
  have row161 : indexedFinalGate [4072, 4056, 4080, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_161
  have row162 : indexedFinalGate [4072, 4056, 4080, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_162
  have row163 : indexedFinalGate [4072, 4056, 4080, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_163
  have row164 : indexedFinalGate [4072, 4056, 4080, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_164
  have row165 : indexedFinalGate [4072, 4056, 4080, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_165
  have row166 : indexedFinalGate [4072, 4056, 4080, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_166
  have row167 : indexedFinalGate [4072, 4056, 4080, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_167
  have row168 : indexedFinalGate [4072, 4056, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_168
  have row169 : indexedFinalGate [4072, 4056, 4080, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_169
  have row170 : indexedFinalGate [4072, 4056, 4080, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_170
  have row171 : indexedFinalGate [4072, 4056, 4080, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_171
  have row172 : indexedFinalGate [4072, 4056, 4080, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_172
  have row173 : indexedFinalGate [4072, 4056, 4080, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_173
  have row174 : indexedFinalGate [4072, 4056, 4080, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_174
  have row175 : indexedFinalGate [4072, 4056, 4080, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_175
  have row176 : indexedFinalGate [4072, 4056, 4080, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_176
  have row177 : indexedFinalGate [4072, 4056, 4080, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_177
  have row178 : indexedFinalGate [4072, 4056, 4080, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_178
  simp only [residualRowsPart0Window6440, List.all_cons, List.all_nil,
    row137, row138, row139, row140, row141, row142, row143, row144, row145, row146, row147, row148, row149, row150, row151, row152, row153, row154, row155, row156, row157, row158, row159, row160, row161, row162, row163, row164, row165, row166, row167, row168, row169, row170, row171, row172, row173, row174, row175, row176, row177, row178, Bool.true_and]

#print axioms original_checked_part0_window_6440_6536

theorem original_checked_part0_window_7400_7528 :
    ((first.drop 7400).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_7400_7528]
  have row179 : indexedFinalGate [3192, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_179
  have row180 : indexedFinalGate [3704, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_180
  have row181 : indexedFinalGate [3704, 3992, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_181
  have row182 : indexedFinalGate [3128, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_182
  have row183 : indexedFinalGate [3640, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_183
  have row184 : indexedFinalGate [3640, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_184
  have row185 : indexedFinalGate [3640, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_185
  have row186 : indexedFinalGate [3896, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_186
  have row187 : indexedFinalGate [3896, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_187
  have row188 : indexedFinalGate [3896, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_188
  have row189 : indexedFinalGate [3896, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_189
  have row190 : indexedFinalGate [3896, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_190
  have row191 : indexedFinalGate [3896, 4056, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_191
  have row192 : indexedFinalGate [4024, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_192
  have row193 : indexedFinalGate [4024, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_193
  have row194 : indexedFinalGate [4024, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_194
  have row195 : indexedFinalGate [4024, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_195
  have row196 : indexedFinalGate [4024, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_196
  have row197 : indexedFinalGate [4024, 4056, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_197
  have row198 : indexedFinalGate [4024, 4056, 4080, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_198
  have row199 : indexedFinalGate [4024, 4056, 4080, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_199
  have row200 : indexedFinalGate [4024, 4056, 4080, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_200
  have row201 : indexedFinalGate [4024, 4056, 4080, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_201
  simp only [residualRowsPart0Window7400, List.all_cons, List.all_nil,
    row179, row180, row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191, row192, row193, row194, row195, row196, row197, row198, row199, row200, row201, Bool.true_and]

#print axioms original_checked_part0_window_7400_7528

theorem original_checked_part0_window_8584_8616 :
    ((first.drop 8584).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part0_window_8584_8616]
  have row202 : indexedFinalGate [3192, 4016, 4040, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_202
  have row203 : indexedFinalGate [3704, 4016, 4040, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_203
  have row204 : indexedFinalGate [3704, 4016, 4040, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4808_row_204
  simp only [residualRowsPart0Window8584, List.all_cons, List.all_nil,
    row202, row203, row204, Bool.true_and]

#print axioms original_checked_part0_window_8584_8616

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
