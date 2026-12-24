module

public import FiniteTopologyR865OrdinaryEightElevenCoreAssembledRouteEvidence
public import FiniteTopologyR865OrdinaryEightElevenCoreModelDepth
public import FiniteTopologyR865OrdinaryEightTenCoreModelProfiles
public import FiniteTopologyR865OrdinaryEightScannedSource

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore

/-- The routed model is certified with shallow target depth, so a deep target
cannot occur in the eleven-point ordinary-core part of the actual domain. -/
theorem excludes_deep_target_of_eleven_point_ordinary_core (M : MarkedOrder.{0}) {b : Nat}
    (size : Nat.card M.Point = 13)
    (irred : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (chain : BeatChainToNoBeat 2 M.Point) :
    ¬ HasAtlasProfile M 8 1 b 2 := by
  intro actual
  classical
  obtain ⟨first,beat,second,again,core⟩ := chain
  have nonbeat := mark_nonbeat_of_depth_two M actual
  obtain ⟨old,known,mark,raw,seen,ord,labels,pin,lastLabel⟩ :=
    actual_two_beat_source_in_scan M size actual nonbeat irred first beat second again core
  obtain ⟨normalized,found,canonical,normalizedOrder,newLabels,whereMarked⟩ :=
    normalize_pruned_source_route M actual nonbeat irred seen ord labels pin first lastLabel beat
  obtain ⟨r,covered,rep,route,marked⟩ :=
    ThirteenElevenCore.FinalRoutes.marked_model_of_existing_route known found canonical normalizedOrder
  let L := ofRows rep 12
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  let transport := newLabels.symm.trans route
  have transportedMark : transport M.mark = L.mark := by
    change route (newLabels.symm M.mark) = (show CategoryOrder rep from (12 : Fin 13))
    have inversePoint : newLabels.symm M.mark = (show CategoryOrder normalizedOrder from mark.castSucc) :=
      (congrArg newLabels.symm whereMarked.symm).trans (newLabels.symm_apply_apply _)
    exact (congrArg route inversePoint).trans marked
  have localProfile := HasAtlasProfile.of_orderIso (M := M) (N := L) transport transportedMark actual
  exact no_eleven_canonical_model_has_deep_target covered rep localProfile

#print axioms excludes_deep_target_of_eleven_point_ordinary_core

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight