module

public import FiniteTopologyR865ResidualEleven1960Empty
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0158
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0175
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0214
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0390
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0670
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0910
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0921
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0922
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0927
public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase1071
public import FiniteTopologyR865FourRoofBoundedMaskBase0025At00000To03518
public import FiniteTopologyR865FourRoofBoundedMaskBase0025At03518To03774
public import FiniteTopologyR865FourRoofBoundedMaskBase0025At03774To04027
public import FiniteTopologyR865FourRoofBoundedMaskBase0025At04027To16384
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At00000To00956
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At00956To01468
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At01468To01853
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At01853To03773
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At03773To04015
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At04015To05950
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At05950To07871
public import FiniteTopologyR865FourRoofBoundedMaskBase0044At07871To16384

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee EmptyProjectedBases
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

open R865TallRoofPermutationRoute

def Handled (bases : List Rows) (models : List (Nat × Rows)) : Prop :=
  ∀ b ∈ bases, ProjectedGeometry.{u} b models

theorem one {b : Rows} {models : List (Nat × Rows)}
    (p : ProjectedGeometry.{u} b models) : Handled.{u} [b] models := by
  intro r present
  rw [List.mem_singleton.mp present]
  exact p

theorem merge_handled {x y : List Rows} {a b : List (Nat × Rows)}
    (hx : Handled.{u} x a) (hy : Handled.{u} y b) : Handled.{u} (x ++ y) (a ++ b) := by
  intro r hit
  rcases List.mem_append.mp hit with left | right
  · exact ProjectedGeometry.extend (hx _ left) (fun _ listed => List.mem_append_left _ listed)
  · exact ProjectedGeometry.extend (hy _ right) (fun _ listed => List.mem_append_right _ listed)

theorem reduce_active {xs : List Rows} {ms : List (Nat × Rows)}
    (known : Handled.{u} xs ms)
    {flags : List Bool}
    (full : (populated.zip flags).map Prod.fst = populated)
    (checked : ((populated.zip flags).filter Prod.snd).map Prod.fst = xs)
    {others : List (Nat × Rows)}
    (residue : Handled.{u} (((populated.zip flags).filter (fun e => !e.2)).map Prod.fst) others) :
    GeometryBank.{u} (ms ++ others) := by
  apply geometry_of_populated
  intro r hr
  rw [← full] at hr
  obtain ⟨e, listed, rfl⟩ := List.mem_map.mp hr
  apply merge_handled known residue
  apply List.mem_append.mpr
  by_cases h : e.2 = true
  · left
    rw [← checked]
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨listed,h⟩,rfl⟩
  · right
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨listed,by simp [h]⟩,rfl⟩

def bank0025 : List (Nat × Rows) := (BoundedMask.Base0025At00000To03518.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0025At03518To03774.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0025At03774To04027.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0025At04027To16384.links.map (fun e => (e.1, e.2.model)))

def parts0025 : List (WideRoofPairRange 7 4 #[BoundedMask.Base0025At00000To03518.base]) := [BoundedMask.Base0025At00000To03518.part, BoundedMask.Base0025At03518To03774.part, BoundedMask.Base0025At03774To04027.part, BoundedMask.Base0025At04027To16384.part]

theorem bank0025_ok : ProjectedGeometry.{u} BoundedMask.Base0025At00000To03518.base bank0025 := by
  apply ProjectedGeometry.of_partition (parts := parts0025)
  · decide +kernel
  intro part hit
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0025At00000To03518.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ listed)))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0025At03518To03774.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed)))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0025At03774To04027.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_right _ listed))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0025At04027To16384.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_right _ listed)
  exact (List.not_mem_nil hit).elim
#print axioms bank0025_ok

def bank0044 : List (Nat × Rows) := (BoundedMask.Base0044At00000To00956.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At00956To01468.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At01468To01853.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At01853To03773.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At03773To04015.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At04015To05950.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At05950To07871.links.map (fun e => (e.1, e.2.model))) ++ (BoundedMask.Base0044At07871To16384.links.map (fun e => (e.1, e.2.model)))

def parts0044 : List (WideRoofPairRange 7 4 #[BoundedMask.Base0044At00000To00956.base]) := [BoundedMask.Base0044At00000To00956.part, BoundedMask.Base0044At00956To01468.part, BoundedMask.Base0044At01468To01853.part, BoundedMask.Base0044At01853To03773.part, BoundedMask.Base0044At03773To04015.part, BoundedMask.Base0044At04015To05950.part, BoundedMask.Base0044At05950To07871.part, BoundedMask.Base0044At07871To16384.part]

theorem bank0044_ok : ProjectedGeometry.{u} BoundedMask.Base0044At00000To00956.base bank0044 := by
  apply ProjectedGeometry.of_partition (parts := parts0044)
  · decide +kernel
  intro part hit
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At00000To00956.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ listed)))))))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At00956To01468.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed)))))))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At01468To01853.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed))))))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At01853To03773.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed)))))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At03773To04015.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed))))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At04015To05950.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed)))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At05950To07871.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_left _ (List.mem_append_right _ listed))
  rcases List.mem_cons.mp hit with hpart | hit
  · subst part
    refine IndexedRoofRouting.mono BoundedMask.Base0044At07871To16384.indexed_routes (fun _ h => h) ?_
    intro item listed
    exact (List.mem_append_right _ listed)
  exact (List.not_mem_nil hit).elim
#print axioms bank0044_ok

def processed : List Rows := ((([BoundedMask.Base0025At00000To03518.base] ++ ([BoundedMask.Base0044At00000To00956.base] ++ [FullProjectedBase.Base0115.base])) ++ ([FullProjectedBase.Base0158.base] ++ ([FullProjectedBase.Base0175.base] ++ [FullProjectedBase.Base0214.base]))) ++ (([FullProjectedBase.Base0390.base] ++ ([FullProjectedBase.Base0670.base] ++ [FullProjectedBase.Base0910.base])) ++ (([FullProjectedBase.Base0921.base] ++ [FullProjectedBase.Base0922.base]) ++ ([FullProjectedBase.Base0927.base] ++ [FullProjectedBase.Base1071.base]))))

def directModels : List (Nat × Rows) := (((bank0025 ++ (bank0044 ++ (FullProjectedBase.Base0115.links.map (fun e => (e.1, e.2.model))))) ++ ((FullProjectedBase.Base0158.links.map (fun e => (e.1, e.2.model))) ++ ((FullProjectedBase.Base0175.links.map (fun e => (e.1, e.2.model))) ++ (FullProjectedBase.Base0214.links.map (fun e => (e.1, e.2.model)))))) ++ (((FullProjectedBase.Base0390.links.map (fun e => (e.1, e.2.model))) ++ ((FullProjectedBase.Base0670.links.map (fun e => (e.1, e.2.model))) ++ (FullProjectedBase.Base0910.links.map (fun e => (e.1, e.2.model))))) ++ (((FullProjectedBase.Base0921.links.map (fun e => (e.1, e.2.model))) ++ (FullProjectedBase.Base0922.links.map (fun e => (e.1, e.2.model)))) ++ ((FullProjectedBase.Base0927.links.map (fun e => (e.1, e.2.model))) ++ (FullProjectedBase.Base1071.links.map (fun e => (e.1, e.2.model)))))))

def flags : List Bool := [false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false]

def remaining : List Rows := ((populated.zip flags).filter (fun e => !e.2)).map Prod.fst

theorem processed_ok : Handled.{u} processed directModels :=
  (merge_handled (merge_handled (merge_handled (one bank0025_ok) (merge_handled (one bank0044_ok) (one FullProjectedBase.Base0115.covers_projection))) (merge_handled (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0158.part rfl rfl FullProjectedBase.Base0158.indexed_routes)) (merge_handled (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0175.part rfl rfl FullProjectedBase.Base0175.indexed_routes)) (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0214.part rfl rfl FullProjectedBase.Base0214.indexed_routes))))) (merge_handled (merge_handled (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0390.part rfl rfl FullProjectedBase.Base0390.indexed_routes)) (merge_handled (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0670.part rfl rfl FullProjectedBase.Base0670.indexed_routes)) (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0910.part rfl rfl FullProjectedBase.Base0910.indexed_routes)))) (merge_handled (merge_handled (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0921.part rfl rfl FullProjectedBase.Base0921.indexed_routes)) (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0922.part rfl rfl FullProjectedBase.Base0922.indexed_routes))) (merge_handled (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base0927.part rfl rfl FullProjectedBase.Base0927.indexed_routes)) (one (ProjectedGeometry.of_full_interval FullProjectedBase.Base1071.part rfl rfl FullProjectedBase.Base1071.indexed_routes))))))


theorem complete : (populated.zip flags).map Prod.fst = populated := by decide +kernel
theorem matched : ((populated.zip flags).filter Prod.snd).map Prod.fst = processed := by
  decide +kernel

theorem reduced {others : List (Nat × Rows)} (h : Handled.{u} remaining others) :
    GeometryBank.{u} (directModels ++ others) :=
  reduce_active processed_ok complete matched h

#print axioms processed_ok
#print axioms complete
#print axioms matched
#print axioms reduced
theorem remaining_count : remaining.length = 72 := by decide +kernel
#print axioms remaining_count

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
