module

public import FiniteTopologyFirstLossDirect0000
public import FiniteTopologyFirstLossDirect0016
public import FiniteTopologyFirstLossDirect0208
public import FiniteTopologyFirstLossDirect0400
public import FiniteTopologyFirstLossDirect0592
public import FiniteTopologyFirstLossDirect0784
public import FiniteTopologyFirstLossDirect0976
public import FiniteTopologyFirstLossDirect1168
public import FiniteTopologyFirstLossDirect1360
public import FiniteTopologyFirstLossDirect1552
public import FiniteTopologyFirstLossDirect1744
public import FiniteTopologyFirstLossDirect1936
public import FiniteTopologyFirstLossDirect2128
public import FiniteTopologyFirstLossDirect2320
public import FiniteTopologyFirstLossDirect2512
public import FiniteTopologyFirstLossDirect2704
public import FiniteTopologyFirstLossDirect2896
public import FiniteTopologyFirstLossDirect3088
public import FiniteTopologyFirstLossDirect3280
public import FiniteTopologyFirstLossDirect3472
public import FiniteTopologyFirstLossDirect3664
public import FiniteTopologyFirstLossDirect3856
public import FiniteTopologyFirstLossDirect4048
public import FiniteTopologyFirstLossDirect4240
public import FiniteTopologyFirstLossDirect4432
public import FiniteTopologyFirstLossDirect4624
public import FiniteTopologyFirstLossDirect4816
public import FiniteTopologyFirstLossDirect5008
public import FiniteTopologyFirstLossDirect5200
public import FiniteTopologyFirstLossDirect5392
public import FiniteTopologyFirstLossDirect5584
public import FiniteTopologyFirstLossWithBoxes000
public import FiniteTopologyFirstLossWithBoxes064
public import FiniteTopologyFirstLossWithBoxes128
public import FiniteTopologyFirstLossWithBoxes192

@[expose] public section

namespace FiniteTopology.FirstLossMatrix
open FirstLossTriples
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
universe w
variable {Y : Type w} [PartialOrder Y]

def basic : List (List (Rows × Rows)) := [batch0000, batch0016, batch0032, batch0048, batch0064, batch0080, batch0096, batch0112, batch0128, batch0144, batch0160, batch0176, batch0192, batch0208, batch0224, batch0240, batch0256, batch0272, batch0288, batch0304, batch0320, batch0336, batch0352, batch0368, batch0384, batch0400, batch0416, batch0432, batch0448, batch0464, batch0480, batch0496, batch0512, batch0528, batch0544, batch0560, batch0576, batch0592, batch0608, batch0624, batch0640, batch0656, batch0672, batch0688, batch0704, batch0720, batch0736, batch0752, batch0768, batch0784, batch0800, batch0816, batch0832, batch0848, batch0864, batch0880, batch0896, batch0912, batch0928, batch0944, batch0960, batch0976, batch0992, batch1008, batch1024, batch1040, batch1056, batch1072, batch1088, batch1104, batch1120, batch1136, batch1152, batch1168, batch1184, batch1200, batch1216, batch1232, batch1248, batch1264, batch1280, batch1296, batch1312, batch1328, batch1344, batch1360, batch1376, batch1392, batch1408, batch1424, batch1440, batch1456, batch1472, batch1488, batch1504, batch1520, batch1536, batch1552, batch1568, batch1584, batch1600, batch1616, batch1632, batch1648, batch1664, batch1680, batch1696, batch1712, batch1728, batch1744, batch1760, batch1776, batch1792, batch1808, batch1824, batch1840, batch1856, batch1872, batch1888, batch1904, batch1920, batch1936, batch1952, batch1968, batch1984, batch2000, batch2016, batch2032, batch2048, batch2064, batch2080, batch2096, batch2112, batch2128, batch2144, batch2160, batch2176, batch2192, batch2208, batch2224, batch2240, batch2256, batch2272, batch2288, batch2304, batch2320, batch2336, batch2352, batch2368, batch2384, batch2400, batch2416, batch2432, batch2448, batch2464, batch2480, batch2496, batch2512, batch2528, batch2544, batch2560, batch2576, batch2592, batch2608, batch2624, batch2640, batch2656, batch2672, batch2688, batch2704, batch2720, batch2736, batch2752, batch2768, batch2784, batch2800, batch2816, batch2832, batch2848, batch2864, batch2880, batch2896, batch2912, batch2928, batch2944, batch2960, batch2976, batch2992, batch3008, batch3024, batch3040, batch3056, batch3072, batch3088, batch3104, batch3120, batch3136, batch3152, batch3168, batch3184, batch3200, batch3216, batch3232, batch3248, batch3264, batch3280, batch3296, batch3312, batch3328, batch3344, batch3360, batch3376, batch3392, batch3408, batch3424, batch3440, batch3456, batch3472, batch3488, batch3504, batch3520, batch3536, batch3552, batch3568, batch3584, batch3600, batch3616, batch3632, batch3648, batch3664, batch3680, batch3696, batch3712, batch3728, batch3744, batch3760, batch3776, batch3792, batch3808, batch3824, batch3840, batch3856, batch3872, batch3888, batch3904, batch3920, batch3936, batch3952, batch3968, batch3984, batch4000, batch4016, batch4032, batch4048, batch4064, batch4080, batch4096, batch4112, batch4128, batch4144, batch4160, batch4176, batch4192, batch4208, batch4224, batch4240, batch4256, batch4272, batch4288, batch4304, batch4320, batch4336, batch4352, batch4368, batch4384, batch4400, batch4416, batch4432, batch4448, batch4464, batch4480, batch4496, batch4512, batch4528, batch4544, batch4560, batch4576, batch4592, batch4608, batch4624, batch4640, batch4656, batch4672, batch4688, batch4704, batch4720, batch4736, batch4752, batch4768, batch4784, batch4800, batch4816, batch4832, batch4848, batch4864, batch4880, batch4896, batch4912, batch4928, batch4944, batch4960, batch4976, batch4992, batch5008, batch5024, batch5040, batch5056, batch5072, batch5088, batch5104, batch5120, batch5136, batch5152, batch5168, batch5184, batch5200, batch5216, batch5232, batch5248, batch5264, batch5280, batch5296, batch5312, batch5328, batch5344, batch5360, batch5376, batch5392, batch5408, batch5424, batch5440, batch5456, batch5472, batch5488, batch5504, batch5520, batch5536, batch5552, batch5568, batch5584, batch5600, batch5616, batch5632, batch5648]

theorem count_basic : (basic.map List.length).sum = 5652 := by decide +kernel
#print axioms count_basic

theorem checked_basic : basic.all (fun xs => xs.all (fun p => direct p.1 p.2)) = true := by
  simp only [basic,List.all_cons,List.all_nil,Bool.true_and,pass0000, pass0016, pass0032, pass0048, pass0064, pass0080, pass0096, pass0112, pass0128, pass0144, pass0160, pass0176, pass0192, pass0208, pass0224, pass0240, pass0256, pass0272, pass0288, pass0304, pass0320, pass0336, pass0352, pass0368, pass0384, pass0400, pass0416, pass0432, pass0448, pass0464, pass0480, pass0496, pass0512, pass0528, pass0544, pass0560, pass0576, pass0592, pass0608, pass0624, pass0640, pass0656, pass0672, pass0688, pass0704, pass0720, pass0736, pass0752, pass0768, pass0784, pass0800, pass0816, pass0832, pass0848, pass0864, pass0880, pass0896, pass0912, pass0928, pass0944, pass0960, pass0976, pass0992, pass1008, pass1024, pass1040, pass1056, pass1072, pass1088, pass1104, pass1120, pass1136, pass1152, pass1168, pass1184, pass1200, pass1216, pass1232, pass1248, pass1264, pass1280, pass1296, pass1312, pass1328, pass1344, pass1360, pass1376, pass1392, pass1408, pass1424, pass1440, pass1456, pass1472, pass1488, pass1504, pass1520, pass1536, pass1552, pass1568, pass1584, pass1600, pass1616, pass1632, pass1648, pass1664, pass1680, pass1696, pass1712, pass1728, pass1744, pass1760, pass1776, pass1792, pass1808, pass1824, pass1840, pass1856, pass1872, pass1888, pass1904, pass1920, pass1936, pass1952, pass1968, pass1984, pass2000, pass2016, pass2032, pass2048, pass2064, pass2080, pass2096, pass2112, pass2128, pass2144, pass2160, pass2176, pass2192, pass2208, pass2224, pass2240, pass2256, pass2272, pass2288, pass2304, pass2320, pass2336, pass2352, pass2368, pass2384, pass2400, pass2416, pass2432, pass2448, pass2464, pass2480, pass2496, pass2512, pass2528, pass2544, pass2560, pass2576, pass2592, pass2608, pass2624, pass2640, pass2656, pass2672, pass2688, pass2704, pass2720, pass2736, pass2752, pass2768, pass2784, pass2800, pass2816, pass2832, pass2848, pass2864, pass2880, pass2896, pass2912, pass2928, pass2944, pass2960, pass2976, pass2992, pass3008, pass3024, pass3040, pass3056, pass3072, pass3088, pass3104, pass3120, pass3136, pass3152, pass3168, pass3184, pass3200, pass3216, pass3232, pass3248, pass3264, pass3280, pass3296, pass3312, pass3328, pass3344, pass3360, pass3376, pass3392, pass3408, pass3424, pass3440, pass3456, pass3472, pass3488, pass3504, pass3520, pass3536, pass3552, pass3568, pass3584, pass3600, pass3616, pass3632, pass3648, pass3664, pass3680, pass3696, pass3712, pass3728, pass3744, pass3760, pass3776, pass3792, pass3808, pass3824, pass3840, pass3856, pass3872, pass3888, pass3904, pass3920, pass3936, pass3952, pass3968, pass3984, pass4000, pass4016, pass4032, pass4048, pass4064, pass4080, pass4096, pass4112, pass4128, pass4144, pass4160, pass4176, pass4192, pass4208, pass4224, pass4240, pass4256, pass4272, pass4288, pass4304, pass4320, pass4336, pass4352, pass4368, pass4384, pass4400, pass4416, pass4432, pass4448, pass4464, pass4480, pass4496, pass4512, pass4528, pass4544, pass4560, pass4576, pass4592, pass4608, pass4624, pass4640, pass4656, pass4672, pass4688, pass4704, pass4720, pass4736, pass4752, pass4768, pass4784, pass4800, pass4816, pass4832, pass4848, pass4864, pass4880, pass4896, pass4912, pass4928, pass4944, pass4960, pass4976, pass4992, pass5008, pass5024, pass5040, pass5056, pass5072, pass5088, pass5104, pass5120, pass5136, pass5152, pass5168, pass5184, pass5200, pass5216, pass5232, pass5248, pass5264, pass5280, pass5296, pass5312, pass5328, pass5344, pass5360, pass5376, pass5392, pass5408, pass5424, pass5440, pass5456, pass5472, pass5488, pass5504, pass5520, pass5536, pass5552, pass5568, pass5584, pass5600, pass5616, pass5632, pass5648]
#print axioms checked_basic

def withBoxes : List (List (Rows × Rows × Evidence × Evidence)) := [family000, family008, family016, family024, family032, family040, family048, family056, family064, family072, family080, family088, family096, family104, family112, family120, family128, family136, family144, family152, family160, family168, family176, family184, family192, family200, family208, family216, family224, family232, family240]

theorem count_withBoxes : (withBoxes.map List.length).sum = 244 := by decide +kernel
#print axioms count_withBoxes

theorem checked_withBoxes : withBoxes.all (fun xs => xs.all (fun p => passing p.1 p.2.1 p.2.2.1 p.2.2.2)) = true := by
  simp only [withBoxes,List.all_cons,List.all_nil,Bool.true_and,witnessed000, witnessed008, witnessed016, witnessed024, witnessed032, witnessed040, witnessed048, witnessed056, witnessed064, witnessed072, witnessed080, witnessed088, witnessed096, witnessed104, witnessed112, witnessed120, witnessed128, witnessed136, witnessed144, witnessed152, witnessed160, witnessed168, witnessed176, witnessed184, witnessed192, witnessed200, witnessed208, witnessed216, witnessed224, witnessed232, witnessed240]
#print axioms checked_withBoxes

def Recorded (Y : Type w) [PartialOrder Y] : Prop :=
  ∃ f : Y ≃ Fin 12,
    (∃ xs ∈ basic, ∃ p ∈ xs, Represents f p.1) ∨
    (∃ xs ∈ withBoxes, ∃ p ∈ xs, Represents f p.1)

theorem tests (h : Recorded Y) : PairTest Y ∧ PairTest Yᵒᵈ := by
  obtain ⟨f,(⟨xs,xh,p,ph,rep⟩|⟨xs,xh,p,ph,rep⟩)⟩ := h
  · exact pair_tests (Y := Y) (u := p.2) rep
      (List.all_eq_true.mp (List.all_eq_true.mp checked_basic xs xh) p ph)
  · exact both_sides (Y := Y) (u := p.2.1) (lower := p.2.2.1) (upper := p.2.2.2) rep
      (List.all_eq_true.mp (List.all_eq_true.mp checked_withBoxes xs xh) p ph)

theorem no_live {P : Type w} [PartialOrder P] [Finite P] {x : P}
    (weak : IsWeakPoint x)
    (live : ∀ v : {z : P // z ≠ x}, ∃ y : {z : P // z ≠ x},
       (x ≤ y.val ∨ y.val ≤ x) ∧ ¬ (v ≤ y ∨ y ≤ v))
    (entry : Recorded {z : P // z ≠ x} ∨ Recorded ({z : P // z ≠ x}ᵒᵈ)) : False := by
  let Q := {z : P // z ≠ x}
  rcases entry with forward | reverse
  · obtain ⟨low,high⟩ := tests forward
    exact closes (OrderIso.refl Q) weak low high live
  · obtain ⟨high,low⟩ := tests (Y := Qᵒᵈ) reverse
    exact closes (OrderIso.refl Q) weak low high live

#print axioms tests
#print axioms no_live
end FiniteTopology.FirstLossMatrix