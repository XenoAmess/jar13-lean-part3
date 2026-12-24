module

public import FiniteTopologyModernSevenTightSplitBank

@[expose] public section

set_option maxRecDepth 65000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routesr6m2part0 : List SplitRoute := [
  ⟨(24,488),24,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(24,496),24,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(40,472),24,![0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(40,496),24,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(48,472),24,![0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(48,488),24,![0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(56,456),25,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(56,464),25,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(56,480),25,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(72,440),24,![0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩,
  ⟨(72,496),24,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(80,440),24,![0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩,
  ⟨(80,488),24,![0, 1, 2, 5, 4, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(88,424),25,![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(88,432),25,![0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(88,480),25,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(96,440),24,![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩,
  ⟨(96,472),24,![0, 1, 2, 5, 6, 4, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(104,408),25,![0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(104,432),25,![0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(104,464),25,![0, 1, 2, 4, 6, 5, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(112,408),25,![0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(112,424),25,![0, 1, 2, 6, 4, 3, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(112,456),25,![0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]⟩
]

private theorem checked_routesr6m2part0 : routesr6m2part0.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part1 : List SplitRoute := [
  ⟨(120,392),25,![0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩,
  ⟨(120,400),25,![0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩,
  ⟨(120,416),25,![0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩,
  ⟨(120,448),25,![0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩,
  ⟨(136,376),24,![0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩,
  ⟨(136,496),24,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(144,376),24,![0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩,
  ⟨(144,488),24,![0, 1, 2, 5, 4, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(152,360),25,![0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(152,368),25,![0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(152,480),25,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(160,376),24,![0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩,
  ⟨(160,472),24,![0, 1, 2, 5, 6, 4, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(168,344),25,![0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(168,368),25,![0, 1, 2, 4, 6, 3, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(168,464),25,![0, 1, 2, 4, 6, 5, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(176,344),25,![0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(176,360),25,![0, 1, 2, 6, 4, 3, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(176,456),25,![0, 1, 2, 6, 4, 5, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(184,328),25,![0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩,
  ⟨(184,336),25,![0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩,
  ⟨(184,352),25,![0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩,
  ⟨(184,448),25,![0, 1, 2, 6, 7, 8, 4, 3, 5, 9, 11, 10]⟩,
  ⟨(192,376),24,![0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩
]

private theorem checked_routesr6m2part1 : routesr6m2part1.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part2 : List SplitRoute := [
  ⟨(192,440),24,![0, 1, 2, 5, 6, 7, 4, 3, 8, 9, 10, 11]⟩,
  ⟨(200,312),25,![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨(200,368),25,![0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]⟩,
  ⟨(200,432),25,![0, 1, 2, 4, 6, 7, 5, 3, 8, 9, 10, 11]⟩,
  ⟨(208,312),25,![0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨(208,360),25,![0, 1, 2, 6, 4, 7, 3, 5, 8, 9, 10, 11]⟩,
  ⟨(208,424),25,![0, 1, 2, 6, 4, 7, 5, 3, 8, 9, 10, 11]⟩,
  ⟨(216,296),25,![0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩,
  ⟨(216,304),25,![0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩,
  ⟨(216,352),25,![0, 1, 2, 6, 7, 4, 3, 8, 5, 9, 11, 10]⟩,
  ⟨(216,416),25,![0, 1, 2, 6, 7, 4, 8, 3, 5, 9, 11, 10]⟩,
  ⟨(224,312),25,![0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨(224,344),25,![0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10, 11]⟩,
  ⟨(224,408),25,![0, 1, 2, 6, 7, 4, 5, 3, 8, 9, 10, 11]⟩,
  ⟨(232,280),25,![0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩,
  ⟨(232,304),25,![0, 1, 2, 6, 4, 3, 7, 8, 5, 9, 11, 10]⟩,
  ⟨(232,336),25,![0, 1, 2, 6, 4, 7, 3, 8, 5, 9, 11, 10]⟩,
  ⟨(232,400),25,![0, 1, 2, 6, 4, 7, 8, 3, 5, 9, 11, 10]⟩,
  ⟨(240,280),25,![0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 11, 10]⟩,
  ⟨(240,296),25,![0, 1, 2, 4, 6, 3, 7, 8, 5, 9, 11, 10]⟩,
  ⟨(240,328),25,![0, 1, 2, 4, 6, 7, 3, 8, 5, 9, 11, 10]⟩,
  ⟨(240,392),25,![0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]⟩,
  ⟨(248,264),24,![0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩,
  ⟨(248,272),24,![0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩
]

private theorem checked_routesr6m2part2 : routesr6m2part2.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part3 : List SplitRoute := [
  ⟨(248,288),24,![0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩,
  ⟨(248,320),24,![0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩,
  ⟨(248,384),24,![0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩,
  ⟨(264,248),24,![0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩,
  ⟨(264,496),24,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(272,248),24,![0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩,
  ⟨(272,488),24,![0, 1, 2, 5, 4, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(280,232),25,![0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩,
  ⟨(280,240),25,![0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]⟩,
  ⟨(280,480),25,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(288,248),24,![0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩,
  ⟨(288,472),24,![0, 1, 2, 5, 6, 4, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(296,216),25,![0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩,
  ⟨(296,240),25,![0, 1, 2, 4, 6, 3, 7, 8, 5, 9, 10, 11]⟩,
  ⟨(296,464),25,![0, 1, 2, 4, 6, 5, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(304,216),25,![0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩,
  ⟨(304,232),25,![0, 1, 2, 6, 4, 3, 7, 8, 5, 9, 10, 11]⟩,
  ⟨(304,456),25,![0, 1, 2, 6, 4, 5, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(312,200),25,![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩,
  ⟨(312,208),25,![0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩,
  ⟨(312,224),25,![0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩,
  ⟨(312,448),25,![0, 1, 2, 6, 7, 8, 4, 5, 3, 9, 11, 10]⟩,
  ⟨(320,248),24,![0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩,
  ⟨(320,440),24,![0, 1, 2, 5, 6, 7, 4, 8, 3, 9, 10, 11]⟩
]

private theorem checked_routesr6m2part3 : routesr6m2part3.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part4 : List SplitRoute := [
  ⟨(328,184),25,![0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩,
  ⟨(328,240),25,![0, 1, 2, 4, 6, 7, 3, 8, 5, 9, 10, 11]⟩,
  ⟨(328,432),25,![0, 1, 2, 4, 6, 7, 5, 8, 3, 9, 10, 11]⟩,
  ⟨(336,184),25,![0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩,
  ⟨(336,232),25,![0, 1, 2, 6, 4, 7, 3, 8, 5, 9, 10, 11]⟩,
  ⟨(336,424),25,![0, 1, 2, 6, 4, 7, 5, 8, 3, 9, 10, 11]⟩,
  ⟨(344,168),25,![0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩,
  ⟨(344,176),25,![0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩,
  ⟨(344,224),25,![0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 11, 10]⟩,
  ⟨(344,416),25,![0, 1, 2, 6, 7, 4, 8, 5, 3, 9, 11, 10]⟩,
  ⟨(352,184),25,![0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩,
  ⟨(352,216),25,![0, 1, 2, 6, 7, 4, 3, 8, 5, 9, 10, 11]⟩,
  ⟨(352,408),25,![0, 1, 2, 6, 7, 4, 5, 8, 3, 9, 10, 11]⟩,
  ⟨(360,152),25,![0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩,
  ⟨(360,176),25,![0, 1, 2, 6, 4, 3, 7, 5, 8, 9, 11, 10]⟩,
  ⟨(360,208),25,![0, 1, 2, 6, 4, 7, 3, 5, 8, 9, 11, 10]⟩,
  ⟨(360,400),25,![0, 1, 2, 6, 4, 7, 8, 5, 3, 9, 11, 10]⟩,
  ⟨(368,152),25,![0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 11, 10]⟩,
  ⟨(368,168),25,![0, 1, 2, 4, 6, 3, 7, 5, 8, 9, 11, 10]⟩,
  ⟨(368,200),25,![0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]⟩,
  ⟨(368,392),25,![0, 1, 2, 4, 6, 7, 8, 5, 3, 9, 11, 10]⟩,
  ⟨(376,136),24,![0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩,
  ⟨(376,144),24,![0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩,
  ⟨(376,160),24,![0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m2part4 : routesr6m2part4.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part5 : List SplitRoute := [
  ⟨(376,192),24,![0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩,
  ⟨(376,384),24,![0, 1, 2, 5, 6, 7, 8, 4, 3, 9, 11, 10]⟩,
  ⟨(384,248),24,![0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩,
  ⟨(384,376),24,![0, 1, 2, 5, 6, 7, 8, 4, 3, 9, 10, 11]⟩,
  ⟨(392,120),25,![0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩,
  ⟨(392,240),25,![0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]⟩,
  ⟨(392,368),25,![0, 1, 2, 4, 6, 7, 8, 5, 3, 9, 10, 11]⟩,
  ⟨(400,120),25,![0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩,
  ⟨(400,232),25,![0, 1, 2, 6, 4, 7, 8, 3, 5, 9, 10, 11]⟩,
  ⟨(400,360),25,![0, 1, 2, 6, 4, 7, 8, 5, 3, 9, 10, 11]⟩,
  ⟨(408,104),25,![0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩,
  ⟨(408,112),25,![0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩,
  ⟨(408,224),25,![0, 1, 2, 6, 7, 4, 5, 3, 8, 9, 11, 10]⟩,
  ⟨(408,352),25,![0, 1, 2, 6, 7, 4, 5, 8, 3, 9, 11, 10]⟩,
  ⟨(416,120),25,![0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩,
  ⟨(416,216),25,![0, 1, 2, 6, 7, 4, 8, 3, 5, 9, 10, 11]⟩,
  ⟨(416,344),25,![0, 1, 2, 6, 7, 4, 8, 5, 3, 9, 10, 11]⟩,
  ⟨(424,88),25,![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩,
  ⟨(424,112),25,![0, 1, 2, 6, 4, 3, 5, 7, 8, 9, 11, 10]⟩,
  ⟨(424,208),25,![0, 1, 2, 6, 4, 7, 5, 3, 8, 9, 11, 10]⟩,
  ⟨(424,336),25,![0, 1, 2, 6, 4, 7, 5, 8, 3, 9, 11, 10]⟩,
  ⟨(432,88),25,![0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 11, 10]⟩,
  ⟨(432,104),25,![0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]⟩,
  ⟨(432,200),25,![0, 1, 2, 4, 6, 7, 5, 3, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m2part5 : routesr6m2part5.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part6 : List SplitRoute := [
  ⟨(432,328),25,![0, 1, 2, 4, 6, 7, 5, 8, 3, 9, 11, 10]⟩,
  ⟨(440,72),24,![0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩,
  ⟨(440,80),24,![0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩,
  ⟨(440,96),24,![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩,
  ⟨(440,192),24,![0, 1, 2, 5, 6, 7, 4, 3, 8, 9, 11, 10]⟩,
  ⟨(440,320),24,![0, 1, 2, 5, 6, 7, 4, 8, 3, 9, 11, 10]⟩,
  ⟨(448,120),25,![0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩,
  ⟨(448,184),25,![0, 1, 2, 6, 7, 8, 4, 3, 5, 9, 10, 11]⟩,
  ⟨(448,312),25,![0, 1, 2, 6, 7, 8, 4, 5, 3, 9, 10, 11]⟩,
  ⟨(456,56),25,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(456,112),25,![0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(456,176),25,![0, 1, 2, 6, 4, 5, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(456,304),25,![0, 1, 2, 6, 4, 5, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(464,56),25,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(464,104),25,![0, 1, 2, 4, 6, 5, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(464,168),25,![0, 1, 2, 4, 6, 5, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(464,296),25,![0, 1, 2, 4, 6, 5, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(472,40),24,![0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(472,48),24,![0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(472,96),24,![0, 1, 2, 5, 6, 4, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(472,160),24,![0, 1, 2, 5, 6, 4, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(472,288),24,![0, 1, 2, 5, 6, 4, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(480,56),25,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(480,88),25,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m2part6 : routesr6m2part6.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2part7 : List SplitRoute := [
  ⟨(480,152),25,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(480,280),25,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(488,24),24,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(488,48),24,![0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(488,80),24,![0, 1, 2, 5, 4, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(488,144),24,![0, 1, 2, 5, 4, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(488,272),24,![0, 1, 2, 5, 4, 6, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(496,24),24,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(496,40),24,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(496,72),24,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(496,136),24,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(496,264),24,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩
]

private theorem checked_routesr6m2part7 : routesr6m2part7.all (fun e => e.check 6 2) = true := by
  decide +kernel

private def routesr6m2 : List SplitRoute := routesr6m2part0 ++ routesr6m2part1 ++ routesr6m2part2 ++ routesr6m2part3 ++ routesr6m2part4 ++ routesr6m2part5 ++ routesr6m2part6 ++ routesr6m2part7

private theorem checksr6m2 : (routesr6m2).all (fun e => e.check 6 2) = true := by
  simp only [routesr6m2, List.all_append, checked_routesr6m2part0, checked_routesr6m2part1, checked_routesr6m2part2, checked_routesr6m2part3, checked_routesr6m2part4, checked_routesr6m2part5, checked_routesr6m2part6, checked_routesr6m2part7, Bool.and_self]

theorem splitResultr6m2 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 2)
    (ord : StrictOrder 12 (splitOrderRows 6 2 masks))
    (actual : HasAtlasProfile (ofRows ord ((2 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((2 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m2) (by decide +kernel) checksr6m2
    mem ord actual

#print axioms splitResultr6m2

private def routesr6m3part0 : List SplitRoute := [
  ⟨(3,5),26,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),26,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),26,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),27,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),26,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),27,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m3part0 : routesr6m3part0.all (fun e => e.check 6 3) = true := by
  decide +kernel

private def routesr6m3 : List SplitRoute := routesr6m3part0

private theorem checksr6m3 : (routesr6m3).all (fun e => e.check 6 3) = true := by
  simp only [routesr6m3, List.all_append, checked_routesr6m3part0, Bool.and_self]

theorem splitResultr6m3 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 3)
    (ord : StrictOrder 12 (splitOrderRows 6 3 masks))
    (actual : HasAtlasProfile (ofRows ord ((3 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((3 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m3) (by decide +kernel) checksr6m3
    mem ord actual

#print axioms splitResultr6m3

private def routesr6m4part0 : List SplitRoute := [
  ⟨(3,5),26,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),26,![1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),26,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),27,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),26,![1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),27,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m4part0 : routesr6m4part0.all (fun e => e.check 6 4) = true := by
  decide +kernel

private def routesr6m4 : List SplitRoute := routesr6m4part0

private theorem checksr6m4 : (routesr6m4).all (fun e => e.check 6 4) = true := by
  simp only [routesr6m4, List.all_append, checked_routesr6m4part0, Bool.and_self]

theorem splitResultr6m4 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 4)
    (ord : StrictOrder 12 (splitOrderRows 6 4 masks))
    (actual : HasAtlasProfile (ofRows ord ((4 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((4 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m4) (by decide +kernel) checksr6m4
    mem ord actual

#print axioms splitResultr6m4

private def routesr6m5part0 : List SplitRoute := [
  ⟨(3,5),26,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),26,![1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),26,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),27,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),26,![1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),27,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m5part0 : routesr6m5part0.all (fun e => e.check 6 5) = true := by
  decide +kernel

private def routesr6m5 : List SplitRoute := routesr6m5part0

private theorem checksr6m5 : (routesr6m5).all (fun e => e.check 6 5) = true := by
  simp only [routesr6m5, List.all_append, checked_routesr6m5part0, Bool.and_self]

theorem splitResultr6m5 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 5)
    (ord : StrictOrder 12 (splitOrderRows 6 5 masks))
    (actual : HasAtlasProfile (ofRows ord ((5 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((5 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m5) (by decide +kernel) checksr6m5
    mem ord actual

#print axioms splitResultr6m5

private def routesr6m6part0 : List SplitRoute := [
  ⟨(3,5),26,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),26,![1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),26,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),27,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),26,![1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),27,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m6part0 : routesr6m6part0.all (fun e => e.check 6 6) = true := by
  decide +kernel

private def routesr6m6 : List SplitRoute := routesr6m6part0

private theorem checksr6m6 : (routesr6m6).all (fun e => e.check 6 6) = true := by
  simp only [routesr6m6, List.all_append, checked_routesr6m6part0, Bool.and_self]

theorem splitResultr6m6 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 6)
    (ord : StrictOrder 12 (splitOrderRows 6 6 masks))
    (actual : HasAtlasProfile (ofRows ord ((6 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((6 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m6) (by decide +kernel) checksr6m6
    mem ord actual

#print axioms splitResultr6m6

private def routesr6m7part0 : List SplitRoute := [
  ⟨(3,5),26,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(3,6),26,![1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(5,3),26,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(5,6),27,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(6,3),26,![1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(6,5),27,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩
]

private theorem checked_routesr6m7part0 : routesr6m7part0.all (fun e => e.check 6 7) = true := by
  decide +kernel

private def routesr6m7 : List SplitRoute := routesr6m7part0

private theorem checksr6m7 : (routesr6m7).all (fun e => e.check 6 7) = true := by
  simp only [routesr6m7, List.all_append, checked_routesr6m7part0, Bool.and_self]

theorem splitResultr6m7 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 7)
    (ord : StrictOrder 12 (splitOrderRows 6 7 masks))
    (actual : HasAtlasProfile (ofRows ord ((7 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((7 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m7) (by decide +kernel) checksr6m7
    mem ord actual

#print axioms splitResultr6m7

private def routesr6m8part0 : List SplitRoute := [
  ⟨(3,5),26,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(3,6),26,![1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(5,3),26,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(5,6),27,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(6,3),26,![1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(6,5),27,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩
]

private theorem checked_routesr6m8part0 : routesr6m8part0.all (fun e => e.check 6 8) = true := by
  decide +kernel

private def routesr6m8 : List SplitRoute := routesr6m8part0

private theorem checksr6m8 : (routesr6m8).all (fun e => e.check 6 8) = true := by
  simp only [routesr6m8, List.all_append, checked_routesr6m8part0, Bool.and_self]

theorem splitResultr6m8 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 6 8)
    (ord : StrictOrder 12 (splitOrderRows 6 8 masks))
    (actual : HasAtlasProfile (ofRows ord ((8 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((8 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr6m8) (by decide +kernel) checksr6m8
    mem ord actual

#print axioms splitResultr6m8

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
