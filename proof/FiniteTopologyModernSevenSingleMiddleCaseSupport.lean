module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenCertifiedBeatCoverTransfer
public import FiniteTopologyModernFirstBeatCoverEntry
public import FiniteTopologyModernSevenHeightOneProfiles

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology

structure OneMiddleExclusion where
  rows : Rows
  mark : Fin 12
  reject : ∀ ord : StrictOrder 12 rows, ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1

def oneMiddleFirstEntry15 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 3, 135, 127, 255],⟨[385, 1153, 386, 514, 1028, 1032, 1040, 1056, 1088, 1154],[⟨2,28,true⟩, ⟨3,29,true⟩, ⟨4,30,true⟩, ⟨5,31,true⟩, ⟨6,32,true⟩, ⟨11,15,true⟩, ⟨12,16,true⟩, ⟨10,14,true⟩, ⟨14,7,false⟩, ⟨15,8,false⟩, ⟨8,34,true⟩, ⟨0,26,true⟩, ⟨16,9,false⟩, ⟨9,35,true⟩, ⟨7,33,true⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨1,27,true⟩, ⟨26,34,true⟩, ⟨27,35,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨30,25,false⟩, ⟨31,25,false⟩, ⟨32,25,false⟩, ⟨25,33,true⟩, ⟨34,33,false⟩, ⟨33,35,true⟩]⟩,⟨[513, 260, 516, 520, 528, 544, 576],[⟨0,18,true⟩, ⟨3,21,true⟩, ⟨4,22,true⟩, ⟨5,23,true⟩, ⟨6,24,true⟩, ⟨10,13,true⟩, ⟨13,2,false⟩, ⟨2,20,true⟩, ⟨18,17,false⟩, ⟨20,17,false⟩, ⟨21,17,false⟩, ⟨22,17,false⟩, ⟨23,17,false⟩, ⟨17,24,true⟩]⟩⟩

theorem oneMiddleFirstCover15 (ord : StrictOrder 11 oneMiddleFirstEntry15.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry15.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover15

def oneMiddleFirstEntry16 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 3, 143, 127, 255],⟨[385, 1153, 514, 520, 528, 576, 1028, 1056, 1154],[⟨2,29,true⟩, ⟨3,22,true⟩, ⟨4,23,true⟩, ⟨5,32,true⟩, ⟨6,25,true⟩, ⟨9,36,true⟩, ⟨11,16,true⟩, ⟨10,15,true⟩, ⟨15,16,true⟩, ⟨16,8,false⟩, ⟨8,35,true⟩, ⟨0,27,true⟩, ⟨7,34,true⟩, ⟨22,18,false⟩, ⟨23,18,false⟩, ⟨25,18,false⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,28,true⟩, ⟨27,35,true⟩, ⟨28,36,true⟩, ⟨29,26,false⟩, ⟨32,26,false⟩, ⟨26,34,true⟩, ⟨35,34,false⟩, ⟨34,36,true⟩]⟩,⟨[513, 260, 264, 386, 516, 544, 1032, 1040, 1088],[⟨0,19,true⟩, ⟨4,31,true⟩, ⟨5,24,true⟩, ⟨6,33,true⟩, ⟨9,17,true⟩, ⟨1,12,true⟩, ⟨7,15,true⟩, ⟨12,17,true⟩, ⟨15,17,true⟩, ⟨17,10,false⟩, ⟨19,18,false⟩, ⟨24,18,false⟩, ⟨18,21,true⟩, ⟨21,2,false⟩, ⟨2,13,true⟩, ⟨13,10,false⟩, ⟨10,14,true⟩, ⟨14,3,false⟩, ⟨3,30,true⟩, ⟨30,26,false⟩, ⟨31,26,false⟩, ⟨26,33,true⟩]⟩⟩

theorem oneMiddleFirstCover16 (ord : StrictOrder 11 oneMiddleFirstEntry16.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry16.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover16

def oneMiddleFirstEntry17 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 3, 159, 127, 255],⟨[544, 260, 385, 386, 520, 528, 1040, 1088, 1153, 1154],[⟨2,13,true⟩, ⟨3,23,true⟩, ⟨5,25,true⟩, ⟨6,34,true⟩, ⟨11,17,true⟩, ⟨12,18,true⟩, ⟨13,10,false⟩, ⟨10,16,true⟩, ⟨16,7,false⟩, ⟨17,8,false⟩, ⟨8,36,true⟩, ⟨0,28,true⟩, ⟨18,9,false⟩, ⟨9,37,true⟩, ⟨1,29,true⟩, ⟨7,35,true⟩, ⟨23,19,false⟩, ⟨25,19,false⟩, ⟨19,24,true⟩, ⟨24,4,false⟩, ⟨4,32,true⟩, ⟨28,36,true⟩, ⟨29,37,true⟩, ⟨32,27,false⟩, ⟨34,27,false⟩, ⟨27,35,true⟩, ⟨36,35,false⟩, ⟨35,37,true⟩]⟩,⟨[1056, 264, 272, 513, 514, 516, 576, 1028, 1032],[⟨0,20,true⟩, ⟨1,21,true⟩, ⟨4,15,true⟩, ⟨5,33,true⟩, ⟨6,26,true⟩, ⟨15,10,false⟩, ⟨10,14,true⟩, ⟨14,3,false⟩, ⟨3,31,true⟩, ⟨20,19,false⟩, ⟨21,19,false⟩, ⟨26,19,false⟩, ⟨19,22,true⟩, ⟨22,2,false⟩, ⟨2,30,true⟩, ⟨30,27,false⟩, ⟨31,27,false⟩, ⟨27,33,true⟩]⟩⟩

theorem oneMiddleFirstCover17 (ord : StrictOrder 11 oneMiddleFirstEntry17.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry17.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover17

def oneMiddleFirstEntry25 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 7, 127, 191, 255],⟨[642, 1154, 272, 288, 544, 641, 644, 1032, 1088, 1153, 1156],[⟨3,34,true⟩, ⟨4,16,true⟩, ⟨6,37,true⟩, ⟨16,11,false⟩, ⟨11,17,true⟩, ⟨17,5,false⟩, ⟨5,25,true⟩, ⟨20,27,true⟩, ⟨21,28,true⟩, ⟨22,29,true⟩, ⟨25,19,false⟩, ⟨19,26,true⟩, ⟨26,7,false⟩, ⟨27,8,false⟩, ⟨8,39,true⟩, ⟨0,31,true⟩, ⟨28,9,false⟩, ⟨9,40,true⟩, ⟨1,32,true⟩, ⟨29,10,false⟩, ⟨10,41,true⟩, ⟨2,33,true⟩, ⟨7,38,true⟩, ⟨31,39,true⟩, ⟨32,40,true⟩, ⟨33,41,true⟩, ⟨34,30,false⟩, ⟨37,30,false⟩, ⟨30,38,true⟩, ⟨39,38,false⟩, ⟨40,38,false⟩, ⟨38,41,true⟩]⟩,⟨[258, 257, 260, 264, 320, 520, 528, 1040, 1056],[⟨0,12,true⟩, ⟨1,13,true⟩, ⟨2,14,true⟩, ⟨5,36,true⟩, ⟨6,18,true⟩, ⟨12,11,false⟩, ⟨13,11,false⟩, ⟨14,11,false⟩, ⟨18,11,false⟩, ⟨11,15,true⟩, ⟨15,3,false⟩, ⟨3,23,true⟩, ⟨23,19,false⟩, ⟨19,24,true⟩, ⟨24,4,false⟩, ⟨4,35,true⟩, ⟨35,30,false⟩, ⟨30,36,true⟩]⟩⟩

theorem oneMiddleFirstCover25 (ord : StrictOrder 11 oneMiddleFirstEntry25.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry25.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover25

def oneMiddleFirstEntry26 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 7, 143, 127, 255],⟨[385, 1153, 386, 388, 1040, 1056, 1088, 1154, 1156],[⟨4,33,true⟩, ⟨5,34,true⟩, ⟨6,35,true⟩, ⟨12,17,true⟩, ⟨13,18,true⟩, ⟨14,19,true⟩, ⟨11,16,true⟩, ⟨16,7,false⟩, ⟨17,8,false⟩, ⟨8,37,true⟩, ⟨0,29,true⟩, ⟨18,9,false⟩, ⟨9,38,true⟩, ⟨1,30,true⟩, ⟨19,10,false⟩, ⟨10,39,true⟩, ⟨2,31,true⟩, ⟨7,36,true⟩, ⟨29,37,true⟩, ⟨30,38,true⟩, ⟨31,39,true⟩, ⟨33,28,false⟩, ⟨34,28,false⟩, ⟨35,28,false⟩, ⟨28,36,true⟩, ⟨37,36,false⟩, ⟨38,36,false⟩, ⟨36,39,true⟩]⟩,⟨[513, 264, 514, 516, 520, 528, 544, 576, 1032],[⟨0,21,true⟩, ⟨1,22,true⟩, ⟨2,23,true⟩, ⟨4,25,true⟩, ⟨5,26,true⟩, ⟨6,27,true⟩, ⟨11,15,true⟩, ⟨15,3,false⟩, ⟨21,20,false⟩, ⟨22,20,false⟩, ⟨23,20,false⟩, ⟨25,20,false⟩, ⟨26,20,false⟩, ⟨27,20,false⟩, ⟨20,24,true⟩, ⟨24,3,false⟩, ⟨3,32,true⟩, ⟨28,32,true⟩]⟩⟩

theorem oneMiddleFirstCover26 (ord : StrictOrder 11 oneMiddleFirstEntry26.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry26.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover26

def oneMiddleFirstEntry27 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 7, 159, 127, 255],⟨[544, 264, 385, 514, 516, 520, 576, 1040, 1153],[⟨1,23,true⟩, ⟨2,24,true⟩, ⟨4,34,true⟩, ⟨5,27,true⟩, ⟨6,28,true⟩, ⟨12,18,true⟩, ⟨17,18,true⟩, ⟨23,21,false⟩, ⟨24,21,false⟩, ⟨27,21,false⟩, ⟨28,21,false⟩, ⟨21,25,true⟩, ⟨25,3,false⟩, ⟨3,15,true⟩, ⟨15,11,false⟩, ⟨11,18,true⟩, ⟨18,8,false⟩, ⟨8,38,true⟩, ⟨0,30,true⟩, ⟨7,37,true⟩, ⟨30,38,true⟩, ⟨34,29,false⟩, ⟨29,37,true⟩, ⟨37,38,true⟩]⟩,⟨[1056, 272, 386, 388, 513, 528, 1032, 1088, 1154, 1156],[⟨0,22,true⟩, ⟨3,33,true⟩, ⟨5,35,true⟩, ⟨6,36,true⟩, ⟨13,19,true⟩, ⟨14,20,true⟩, ⟨22,21,false⟩, ⟨21,26,true⟩, ⟨26,4,false⟩, ⟨4,16,true⟩, ⟨16,11,false⟩, ⟨11,17,true⟩, ⟨17,7,false⟩, ⟨19,9,false⟩, ⟨9,39,true⟩, ⟨1,31,true⟩, ⟨20,10,false⟩, ⟨10,40,true⟩, ⟨2,32,true⟩, ⟨7,37,true⟩, ⟨31,39,true⟩, ⟨32,40,true⟩, ⟨33,29,false⟩, ⟨35,29,false⟩, ⟨36,29,false⟩, ⟨29,37,true⟩, ⟨39,37,false⟩, ⟨37,40,true⟩]⟩⟩

theorem oneMiddleFirstCover27 (ord : StrictOrder 11 oneMiddleFirstEntry27.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry27.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover27

def oneMiddleFirstEntry32 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 15, 127, 255, 255],⟨[257, 258, 260, 264, 272, 288, 544, 576, 1040],[⟨0,13,true⟩, ⟨1,14,true⟩, ⟨2,15,true⟩, ⟨3,16,true⟩, ⟨6,27,true⟩, ⟨13,12,false⟩, ⟨14,12,false⟩, ⟨15,12,false⟩, ⟨16,12,false⟩, ⟨27,20,false⟩, ⟨20,26,true⟩, ⟨26,5,false⟩, ⟨5,18,true⟩, ⟨18,12,false⟩, ⟨12,17,true⟩, ⟨17,4,false⟩, ⟨4,38,true⟩, ⟨33,38,true⟩]⟩,⟨[320, 528, 641, 642, 644, 648, 1056, 1088, 1153, 1154, 1156, 1160],[⟨4,25,true⟩, ⟨5,39,true⟩, ⟨12,19,true⟩, ⟨19,6,false⟩, ⟨6,40,true⟩, ⟨21,29,true⟩, ⟨22,30,true⟩, ⟨23,31,true⟩, ⟨24,32,true⟩, ⟨25,20,false⟩, ⟨20,28,true⟩, ⟨28,7,false⟩, ⟨29,8,false⟩, ⟨8,42,true⟩, ⟨0,34,true⟩, ⟨30,9,false⟩, ⟨9,43,true⟩, ⟨1,35,true⟩, ⟨31,10,false⟩, ⟨10,44,true⟩, ⟨2,36,true⟩, ⟨32,11,false⟩, ⟨11,45,true⟩, ⟨3,37,true⟩, ⟨7,41,true⟩, ⟨34,42,true⟩, ⟨35,43,true⟩, ⟨36,44,true⟩, ⟨37,45,true⟩, ⟨39,33,false⟩, ⟨40,33,false⟩, ⟨33,41,true⟩, ⟨42,41,false⟩, ⟨43,41,false⟩, ⟨44,41,false⟩, ⟨41,45,true⟩]⟩⟩

theorem oneMiddleFirstCover32 (ord : StrictOrder 11 oneMiddleFirstEntry32.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry32.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover32

def oneMiddleFirstEntry33 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 15, 159, 127, 255],⟨[385, 1153, 386, 388, 392, 1056, 1088, 1154, 1156, 1160],[⟨5,37,true⟩, ⟨6,38,true⟩, ⟨13,19,true⟩, ⟨14,20,true⟩, ⟨15,21,true⟩, ⟨16,22,true⟩, ⟨12,18,true⟩, ⟨18,7,false⟩, ⟨19,8,false⟩, ⟨8,40,true⟩, ⟨0,32,true⟩, ⟨20,9,false⟩, ⟨9,41,true⟩, ⟨1,33,true⟩, ⟨21,10,false⟩, ⟨10,42,true⟩, ⟨2,34,true⟩, ⟨22,11,false⟩, ⟨11,43,true⟩, ⟨3,35,true⟩, ⟨7,39,true⟩, ⟨32,40,true⟩, ⟨33,41,true⟩, ⟨34,42,true⟩, ⟨35,43,true⟩, ⟨37,31,false⟩, ⟨38,31,false⟩, ⟨31,39,true⟩, ⟨40,39,false⟩, ⟨41,39,false⟩, ⟨42,39,false⟩, ⟨39,43,true⟩]⟩,⟨[513, 272, 514, 516, 520, 528, 544, 576, 1040],[⟨0,24,true⟩, ⟨1,25,true⟩, ⟨2,26,true⟩, ⟨3,27,true⟩, ⟨5,29,true⟩, ⟨6,30,true⟩, ⟨12,17,true⟩, ⟨17,4,false⟩, ⟨24,23,false⟩, ⟨25,23,false⟩, ⟨26,23,false⟩, ⟨27,23,false⟩, ⟨29,23,false⟩, ⟨30,23,false⟩, ⟨23,28,true⟩, ⟨28,4,false⟩, ⟨4,36,true⟩, ⟨31,36,true⟩]⟩⟩

theorem oneMiddleFirstCover33 (ord : StrictOrder 11 oneMiddleFirstEntry33.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry33.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover33

def oneMiddleFirstEntry34 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 15, 191, 127, 255],⟨[386, 1154, 388, 392, 528, 544, 576, 1040, 1153, 1156, 1160],[⟨5,30,true⟩, ⟨6,31,true⟩, ⟨8,41,true⟩, ⟨0,33,true⟩, ⟨14,21,true⟩, ⟨15,22,true⟩, ⟨16,23,true⟩, ⟨12,19,true⟩, ⟨19,7,false⟩, ⟨21,9,false⟩, ⟨9,42,true⟩, ⟨1,34,true⟩, ⟨22,10,false⟩, ⟨10,43,true⟩, ⟨2,35,true⟩, ⟨23,11,false⟩, ⟨11,44,true⟩, ⟨3,36,true⟩, ⟨7,40,true⟩, ⟨30,24,false⟩, ⟨31,24,false⟩, ⟨24,29,true⟩, ⟨29,4,false⟩, ⟨4,37,true⟩, ⟨33,41,true⟩, ⟨34,42,true⟩, ⟨35,43,true⟩, ⟨36,44,true⟩, ⟨37,32,false⟩, ⟨32,40,true⟩, ⟨41,40,false⟩, ⟨42,40,false⟩, ⟨43,40,false⟩, ⟨40,44,true⟩]⟩,⟨[514, 272, 288, 385, 513, 516, 520, 1056, 1088],[⟨1,26,true⟩, ⟨2,27,true⟩, ⟨3,28,true⟩, ⟨4,17,true⟩, ⟨6,39,true⟩, ⟨8,20,true⟩, ⟨7,19,true⟩, ⟨13,20,true⟩, ⟨17,12,false⟩, ⟨19,20,true⟩, ⟨26,24,false⟩, ⟨27,24,false⟩, ⟨28,24,false⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,20,true⟩, ⟨20,12,false⟩, ⟨12,18,true⟩, ⟨18,5,false⟩, ⟨5,38,true⟩, ⟨38,32,false⟩, ⟨32,39,true⟩]⟩⟩

theorem oneMiddleFirstCover34 (ord : StrictOrder 11 oneMiddleFirstEntry34.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry34.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover34

def oneMiddleFirstEntry36 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 31, 127, 255, 255],⟨[644, 1156, 288, 544, 641, 642, 648, 656, 1088, 1153, 1154, 1160],[⟨6,42,true⟩, ⟨12,34,true⟩, ⟨4,26,true⟩, ⟨13,19,true⟩, ⟨19,5,false⟩, ⟨5,27,true⟩, ⟨22,30,true⟩, ⟨23,31,true⟩, ⟨24,32,true⟩, ⟨25,33,true⟩, ⟨26,34,true⟩, ⟨27,21,false⟩, ⟨21,29,true⟩, ⟨29,7,false⟩, ⟨30,8,false⟩, ⟨8,44,true⟩, ⟨0,36,true⟩, ⟨31,9,false⟩, ⟨9,45,true⟩, ⟨1,37,true⟩, ⟨32,10,false⟩, ⟨10,46,true⟩, ⟨2,38,true⟩, ⟨33,11,false⟩, ⟨11,47,true⟩, ⟨3,39,true⟩, ⟨34,7,false⟩, ⟨7,43,true⟩, ⟨36,44,true⟩, ⟨37,45,true⟩, ⟨38,46,true⟩, ⟨39,47,true⟩, ⟨42,35,false⟩, ⟨35,43,true⟩, ⟨44,43,false⟩, ⟨45,43,false⟩, ⟨46,43,false⟩, ⟨43,47,true⟩]⟩,⟨[260, 257, 258, 264, 272, 320, 576, 1056, 1168],[⟨0,14,true⟩, ⟨1,15,true⟩, ⟨2,16,true⟩, ⟨3,17,true⟩, ⟨5,41,true⟩, ⟨12,48,true⟩, ⟨7,43,true⟩, ⟨14,13,false⟩, ⟨15,13,false⟩, ⟨16,13,false⟩, ⟨17,13,false⟩, ⟨21,28,true⟩, ⟨28,6,false⟩, ⟨6,20,true⟩, ⟨20,13,false⟩, ⟨13,18,true⟩, ⟨18,4,false⟩, ⟨4,40,true⟩, ⟨40,48,true⟩, ⟨41,35,false⟩, ⟨35,43,true⟩, ⟨43,48,true⟩]⟩⟩

theorem oneMiddleFirstCover36 (ord : StrictOrder 11 oneMiddleFirstEntry36.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry36.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover36

def oneMiddleFirstEntry37 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 31, 191, 127, 255],⟨[385, 1153, 386, 388, 392, 400, 1088, 1154, 1156, 1160, 1168],[⟨6,41,true⟩, ⟨14,21,true⟩, ⟨15,22,true⟩, ⟨16,23,true⟩, ⟨17,24,true⟩, ⟨18,25,true⟩, ⟨13,20,true⟩, ⟨20,7,false⟩, ⟨21,8,false⟩, ⟨8,43,true⟩, ⟨0,35,true⟩, ⟨22,9,false⟩, ⟨9,44,true⟩, ⟨1,36,true⟩, ⟨23,10,false⟩, ⟨10,45,true⟩, ⟨2,37,true⟩, ⟨24,11,false⟩, ⟨11,46,true⟩, ⟨3,38,true⟩, ⟨25,12,false⟩, ⟨12,47,true⟩, ⟨4,39,true⟩, ⟨7,42,true⟩, ⟨35,43,true⟩, ⟨36,44,true⟩, ⟨37,45,true⟩, ⟨38,46,true⟩, ⟨39,47,true⟩, ⟨41,34,false⟩, ⟨34,42,true⟩, ⟨43,42,false⟩, ⟨44,42,false⟩, ⟨45,42,false⟩, ⟨46,42,false⟩, ⟨42,47,true⟩]⟩,⟨[513, 288, 514, 516, 520, 528, 544, 576, 1056],[⟨0,27,true⟩, ⟨1,28,true⟩, ⟨2,29,true⟩, ⟨3,30,true⟩, ⟨4,31,true⟩, ⟨6,33,true⟩, ⟨13,19,true⟩, ⟨19,5,false⟩, ⟨27,26,false⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨30,26,false⟩, ⟨31,26,false⟩, ⟨33,26,false⟩, ⟨26,32,true⟩, ⟨32,5,false⟩, ⟨5,40,true⟩, ⟨34,40,true⟩]⟩⟩

theorem oneMiddleFirstCover37 (ord : StrictOrder 11 oneMiddleFirstEntry37.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry37.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover37

def oneMiddleFirstEntry40 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 63, 127, 255, 255],⟨[641, 1153, 642, 644, 648, 656, 672, 1154, 1156, 1160, 1168, 1184],[⟨23,31,true⟩, ⟨24,32,true⟩, ⟨25,33,true⟩, ⟨26,34,true⟩, ⟨27,35,true⟩, ⟨28,36,true⟩, ⟨22,30,true⟩, ⟨30,7,false⟩, ⟨31,8,false⟩, ⟨8,46,true⟩, ⟨0,38,true⟩, ⟨32,9,false⟩, ⟨9,47,true⟩, ⟨1,39,true⟩, ⟨33,10,false⟩, ⟨10,48,true⟩, ⟨2,40,true⟩, ⟨34,11,false⟩, ⟨11,49,true⟩, ⟨3,41,true⟩, ⟨35,12,false⟩, ⟨12,50,true⟩, ⟨4,42,true⟩, ⟨36,13,false⟩, ⟨13,51,true⟩, ⟨5,43,true⟩, ⟨7,45,true⟩, ⟨38,46,true⟩, ⟨39,47,true⟩, ⟨40,48,true⟩, ⟨41,49,true⟩, ⟨42,50,true⟩, ⟨43,51,true⟩, ⟨37,45,true⟩, ⟨46,45,false⟩, ⟨47,45,false⟩, ⟨48,45,false⟩, ⟨49,45,false⟩, ⟨50,45,false⟩, ⟨45,51,true⟩]⟩,⟨[257, 258, 260, 264, 272, 288, 320, 576, 1088],[⟨0,15,true⟩, ⟨1,16,true⟩, ⟨2,17,true⟩, ⟨3,18,true⟩, ⟨4,19,true⟩, ⟨5,20,true⟩, ⟨15,14,false⟩, ⟨16,14,false⟩, ⟨17,14,false⟩, ⟨18,14,false⟩, ⟨19,14,false⟩, ⟨20,14,false⟩, ⟨14,21,true⟩, ⟨21,6,false⟩, ⟨22,29,true⟩, ⟨29,6,false⟩, ⟨6,44,true⟩, ⟨37,44,true⟩]⟩⟩

theorem oneMiddleFirstCover40 (ord : StrictOrder 11 oneMiddleFirstEntry40.rows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  oneMiddleFirstEntry40.sound (by decide +kernel) ord

#print axioms oneMiddleFirstCover40

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
