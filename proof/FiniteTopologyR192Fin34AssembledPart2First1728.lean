module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192Fin34AssembledPart2First1088
public import FiniteTopologyR192IndexedAttachmentPart2Gate19088To19216
public import FiniteTopologyR192IndexedAttachmentPart2Gate19216To19344
public import FiniteTopologyR192IndexedAttachmentPart2Gate19344To19408
public import FiniteTopologyR192OriginalFin34Part2Gate19408To19664
public import FiniteTopologyR192OriginalFin34Part2Gate19664To19728
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0136To0144
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0144To0152
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0152To0160
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0160To0168
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0168To0176
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0176To0184
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0184To0192
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0192To0200
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0200To0208
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0208To0216
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0216To0224
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0224To0232
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0232To0240
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0240To0248
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0248To0256
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0256To0264
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0264To0272
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0272To0280
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part2_window_19088_19216 :
    ((third.drop 1088).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_19088_19216]
  have row0137 : indexedFinalGate [3600, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0137
  have row0138 : indexedFinalGate [3600, 4072, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0138
  have row0139 : indexedFinalGate [3600, 4072, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0139
  have row0140 : indexedFinalGate [3856, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0140
  have row0141 : indexedFinalGate [3856, 4072, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0141
  have row0142 : indexedFinalGate [3856, 4072, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0142
  have row0143 : indexedFinalGate [3856, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0143
  have row0144 : indexedFinalGate [3856, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0144
  have row0145 : indexedFinalGate [3856, 4072, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0145
  have row0146 : indexedFinalGate [3856, 4072, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0146
  have row0147 : indexedFinalGate [3856, 4072, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0147
  have row0148 : indexedFinalGate [3856, 4072, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0148
  have row0149 : indexedFinalGate [3856, 4072, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0149
  have row0150 : indexedFinalGate [3856, 4072, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0150
  have row0151 : indexedFinalGate [3984, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0151
  have row0152 : indexedFinalGate [3984, 4072, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0152
  have row0153 : indexedFinalGate [3984, 4072, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0153
  have row0154 : indexedFinalGate [3984, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0154
  have row0155 : indexedFinalGate [3984, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0155
  have row0156 : indexedFinalGate [3984, 4072, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0156
  have row0157 : indexedFinalGate [3984, 4072, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0157
  have row0158 : indexedFinalGate [3984, 4072, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0158
  have row0159 : indexedFinalGate [3984, 4072, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0159
  have row0160 : indexedFinalGate [3984, 4072, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0160
  have row0161 : indexedFinalGate [3984, 4072, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0161
  have row0162 : indexedFinalGate [3984, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0162
  have row0163 : indexedFinalGate [3984, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0163
  have row0164 : indexedFinalGate [3984, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0164
  have row0165 : indexedFinalGate [3984, 4072, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0165
  have row0166 : indexedFinalGate [3984, 4072, 4088, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0166
  have row0167 : indexedFinalGate [3984, 4072, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0167
  have row0168 : indexedFinalGate [3984, 4072, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0168
  have row0169 : indexedFinalGate [3984, 4072, 4088, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0169
  have row0170 : indexedFinalGate [3984, 4072, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0170
  have row0171 : indexedFinalGate [3984, 4072, 4088, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0171
  have row0172 : indexedFinalGate [3984, 4072, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0172
  have row0173 : indexedFinalGate [3984, 4072, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0173
  have row0174 : indexedFinalGate [4048, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0174
  have row0175 : indexedFinalGate [4048, 4072, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0175
  have row0176 : indexedFinalGate [4048, 4072, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0176
  simp only [residualRowsPart2Window19088, List.all_cons, List.all_nil,
    row0137, row0138, row0139, row0140, row0141, row0142, row0143, row0144, row0145, row0146, row0147, row0148, row0149, row0150, row0151, row0152, row0153, row0154, row0155, row0156, row0157, row0158, row0159, row0160, row0161, row0162, row0163, row0164, row0165, row0166, row0167, row0168, row0169, row0170, row0171, row0172, row0173, row0174, row0175, row0176, Bool.true_and]

#print axioms original_checked_part2_window_19088_19216

theorem original_checked_part2_window_19216_19344 :
    ((third.drop 1216).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_19216_19344]
  have row0177 : indexedFinalGate [4048, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0177
  have row0178 : indexedFinalGate [4048, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0178
  have row0179 : indexedFinalGate [4048, 4072, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0179
  have row0180 : indexedFinalGate [4048, 4072, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0180
  have row0181 : indexedFinalGate [4048, 4072, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0181
  have row0182 : indexedFinalGate [4048, 4072, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0182
  have row0183 : indexedFinalGate [4048, 4072, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0183
  have row0184 : indexedFinalGate [4048, 4072, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0184
  have row0185 : indexedFinalGate [4048, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0185
  have row0186 : indexedFinalGate [4048, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0186
  have row0187 : indexedFinalGate [4048, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0187
  have row0188 : indexedFinalGate [4048, 4072, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0188
  have row0189 : indexedFinalGate [4048, 4072, 4088, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0189
  have row0190 : indexedFinalGate [4048, 4072, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0190
  have row0191 : indexedFinalGate [4048, 4072, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0191
  have row0192 : indexedFinalGate [4048, 4072, 4088, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0192
  have row0193 : indexedFinalGate [4048, 4072, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0193
  have row0194 : indexedFinalGate [4048, 4072, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0194
  have row0195 : indexedFinalGate [4048, 4072, 4088, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0195
  have row0196 : indexedFinalGate [4048, 4072, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0196
  have row0197 : indexedFinalGate [4048, 4072, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0197
  have row0198 : indexedFinalGate [4048, 4072, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0198
  have row0199 : indexedFinalGate [4048, 4072, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0199
  have row0200 : indexedFinalGate [4048, 4072, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0200
  have row0201 : indexedFinalGate [4048, 4072, 4088, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0201
  have row0202 : indexedFinalGate [4048, 4072, 4088, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0202
  have row0203 : indexedFinalGate [4048, 4072, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0203
  have row0204 : indexedFinalGate [4048, 4072, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0204
  have row0205 : indexedFinalGate [4048, 4072, 4088, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0205
  have row0206 : indexedFinalGate [4048, 4072, 4088, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0206
  have row0207 : indexedFinalGate [4048, 4072, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0207
  have row0208 : indexedFinalGate [4048, 4072, 4088, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0208
  have row0209 : indexedFinalGate [4048, 4072, 4088, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0209
  have row0210 : indexedFinalGate [4048, 4072, 4088, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0210
  have row0211 : indexedFinalGate [4048, 4072, 4088, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0211
  have row0212 : indexedFinalGate [4048, 4072, 4088, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0212
  have row0213 : indexedFinalGate [4048, 4072, 4088, 3648, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0213
  have row0214 : indexedFinalGate [4080, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0214
  have row0215 : indexedFinalGate [4080, 4072, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0215
  have row0216 : indexedFinalGate [4080, 4072, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0216
  have row0217 : indexedFinalGate [4080, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0217
  have row0218 : indexedFinalGate [4080, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0218
  have row0219 : indexedFinalGate [4080, 4072, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0219
  have row0220 : indexedFinalGate [4080, 4072, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0220
  have row0221 : indexedFinalGate [4080, 4072, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0221
  have row0222 : indexedFinalGate [4080, 4072, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0222
  have row0223 : indexedFinalGate [4080, 4072, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0223
  have row0224 : indexedFinalGate [4080, 4072, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0224
  have row0225 : indexedFinalGate [4080, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0225
  have row0226 : indexedFinalGate [4080, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0226
  have row0227 : indexedFinalGate [4080, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0227
  have row0228 : indexedFinalGate [4080, 4072, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0228
  have row0229 : indexedFinalGate [4080, 4072, 4088, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0229
  have row0230 : indexedFinalGate [4080, 4072, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0230
  have row0231 : indexedFinalGate [4080, 4072, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0231
  have row0232 : indexedFinalGate [4080, 4072, 4088, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0232
  have row0233 : indexedFinalGate [4080, 4072, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0233
  have row0234 : indexedFinalGate [4080, 4072, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0234
  have row0235 : indexedFinalGate [4080, 4072, 4088, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0235
  have row0236 : indexedFinalGate [4080, 4072, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0236
  have row0237 : indexedFinalGate [4080, 4072, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0237
  have row0238 : indexedFinalGate [4080, 4072, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0238
  have row0239 : indexedFinalGate [4080, 4072, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0239
  have row0240 : indexedFinalGate [4080, 4072, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0240
  have row0241 : indexedFinalGate [4080, 4072, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0241
  have row0242 : indexedFinalGate [4080, 4072, 4088, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0242
  simp only [residualRowsPart2Window19216, List.all_cons, List.all_nil,
    row0177, row0178, row0179, row0180, row0181, row0182, row0183, row0184, row0185, row0186, row0187, row0188, row0189, row0190, row0191, row0192, row0193, row0194, row0195, row0196, row0197, row0198, row0199, row0200, row0201, row0202, row0203, row0204, row0205, row0206, row0207, row0208, row0209, row0210, row0211, row0212, row0213, row0214, row0215, row0216, row0217, row0218, row0219, row0220, row0221, row0222, row0223, row0224, row0225, row0226, row0227, row0228, row0229, row0230, row0231, row0232, row0233, row0234, row0235, row0236, row0237, row0238, row0239, row0240, row0241, row0242, Bool.true_and]

#print axioms original_checked_part2_window_19216_19344

theorem original_checked_part2_window_19344_19408 :
    ((third.drop 1344).take 64).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_19344_19408]
  have row0243 : indexedFinalGate [4080, 4072, 4088, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0243
  have row0244 : indexedFinalGate [4080, 4072, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0244
  have row0245 : indexedFinalGate [4080, 4072, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0245
  have row0246 : indexedFinalGate [4080, 4072, 4088, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0246
  have row0247 : indexedFinalGate [4080, 4072, 4088, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0247
  have row0248 : indexedFinalGate [4080, 4072, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0248
  have row0249 : indexedFinalGate [4080, 4072, 4088, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0249
  have row0250 : indexedFinalGate [4080, 4072, 4088, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0250
  have row0251 : indexedFinalGate [4080, 4072, 4088, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0251
  have row0252 : indexedFinalGate [4080, 4072, 4088, 3776, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0252
  have row0253 : indexedFinalGate [4080, 4072, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0253
  have row0254 : indexedFinalGate [4080, 4072, 4088, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0254
  have row0255 : indexedFinalGate [4080, 4072, 4088, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0255
  have row0256 : indexedFinalGate [4080, 4072, 4088, 3648, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0256
  have row0257 : indexedFinalGate [4080, 4072, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0257
  have row0258 : indexedFinalGate [4080, 4072, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0258
  have row0259 : indexedFinalGate [4080, 4072, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0259
  have row0260 : indexedFinalGate [4080, 4072, 4088, 992, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0260
  have row0261 : indexedFinalGate [4080, 4072, 4088, 3040, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0261
  have row0262 : indexedFinalGate [4080, 4072, 4088, 480, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0262
  have row0263 : indexedFinalGate [4080, 4072, 4088, 2528, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0263
  have row0264 : indexedFinalGate [4080, 4072, 4088, 3552, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0264
  have row0265 : indexedFinalGate [4080, 4072, 4088, 224, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0265
  have row0266 : indexedFinalGate [4080, 4072, 4088, 2272, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0266
  have row0267 : indexedFinalGate [4080, 4072, 4088, 3296, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0267
  have row0268 : indexedFinalGate [4080, 4072, 4088, 3808, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0268
  have row0269 : indexedFinalGate [4080, 4072, 4088, 96, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0269
  have row0270 : indexedFinalGate [4080, 4072, 4088, 2144, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0270
  have row0271 : indexedFinalGate [4080, 4072, 4088, 3168, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0271
  have row0272 : indexedFinalGate [4080, 4072, 4088, 3680, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0272
  have row0273 : indexedFinalGate [4080, 4072, 4088, 2080, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0273
  have row0274 : indexedFinalGate [4080, 4072, 4088, 3104, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0274
  have row0275 : indexedFinalGate [4080, 4072, 4088, 3616, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0275
  simp only [residualRowsPart2Window19344, List.all_cons, List.all_nil,
    row0243, row0244, row0245, row0246, row0247, row0248, row0249, row0250, row0251, row0252, row0253, row0254, row0255, row0256, row0257, row0258, row0259, row0260, row0261, row0262, row0263, row0264, row0265, row0266, row0267, row0268, row0269, row0270, row0271, row0272, row0273, row0274, row0275, Bool.true_and]

#print axioms original_checked_part2_window_19344_19408

/-- The first 1,728 original rows of the third Fin34 partition. -/
theorem original_checked_part2_prefix_1728 :
    (third.take 1728).all coveredCached = true := by
  have through1216 : (third.take 1216).all coveredCached = true := by
    simpa only [show (1088 + 128 : Nat) = 1216 by rfl] using
      all_take_add third coveredCached (first := 1088) (width := 128)
        original_checked_part2_prefix_1088 original_checked_part2_window_19088_19216
  have through1344 : (third.take 1344).all coveredCached = true := by
    simpa only [show (1216 + 128 : Nat) = 1344 by rfl] using
      all_take_add third coveredCached (first := 1216) (width := 128)
        through1216 original_checked_part2_window_19216_19344
  have through1408 : (third.take 1408).all coveredCached = true := by
    simpa only [show (1344 + 64 : Nat) = 1408 by rfl] using
      all_take_add third coveredCached (first := 1344) (width := 64)
        through1344 original_checked_part2_window_19344_19408
  have through1664 : (third.take 1664).all coveredCached = true := by
    simpa only [show (1408 + 256 : Nat) = 1664 by rfl] using
      all_take_add third coveredCached (first := 1408) (width := 256)
        through1408 original_checked_part2_window_19408_19664
  simpa only [show (1664 + 64 : Nat) = 1728 by rfl] using
    all_take_add third coveredCached (first := 1664) (width := 64)
      through1664 original_checked_part2_window_19664_19728

#print axioms original_checked_part2_prefix_1728

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
