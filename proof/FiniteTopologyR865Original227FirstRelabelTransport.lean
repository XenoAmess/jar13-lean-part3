module

public import FiniteTopologyR865Original227FirstCertificate
public import FiniteTopologyLSMarkedWeakInsertionReverse

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat

private theorem original227_beat_at_image
    {P Q : Type} [PartialOrder P] [PartialOrder Q] (map : P ≃o Q) (p : P)
    (beat : UpBeat p ∨ DownBeat p) : UpBeat (map p) ∨ DownBeat (map p) := by
  rcases beat with ⟨v, below, least⟩ | ⟨v, above, greatest⟩
  · left
    refine ⟨map v, map.strictMono below, fun z hz => ?_⟩
    have old : p < map.symm z := by simpa using map.symm.strictMono hz
    simpa using map.monotone (least _ old)
  · right
    refine ⟨map v, map.strictMono above, fun z hz => ?_⟩
    have old : map.symm z < p := by simpa using map.symm.strictMono hz
    simpa using map.monotone (greatest _ old)

/-- An isomorphism of the first insertion transports every admissible second insertion
    through its pinned encoding and reuses the already checked donor floor. -/
theorem original227_floor_of_relabelled_first_certificate
    {r r' : Rows} {d d' e : DownUpDescriptor} (p x p' x' : Fin 11) (w : Fin 12)
    (middle : StrictOrder 12 (appendDownUp 11 r d))
    (donor : StrictOrder 12 (appendDownUp 11 r' d'))
    (full : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 r d) e))
    (map : CategoryOrder donor ≃o CategoryOrder middle)
    (mapP : map p'.castSucc = p.castSucc)
    (mapX : map x'.castSucc = x.castSucc)
    (hit : x = p ∨ x.castSucc = w)
    (second : (w,e) ∈ original227IndexedSeconds r (p,d))
    (certificate : Original227FirstCertificate r' p' d')
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder full)) 7)
    (weak : IsWeakPoint (show CategoryOrder full from x.castSucc.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder full from x.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder full from x.castSucc.castSucc)))
    {b : Nat}
    (cover : HasCategoricalOpenCover
      (WithLowerSet {z : CategoryOrder full // z ≠ x.castSucc.castSucc}) b) : 3 ≤ b := by
  let w' : Fin 12 := map.symm w
  have hw : map w' = w := map.apply_symm_apply w
  let base := map.trans (appendDownUpDeleteLastOrderIso middle full)
  let pin := encodePinnedDownUp donor (show CategoryOrder full from Fin.last 12) base
  have witness := (appendDownUp_beatWitness_iff full w).mpr (cachedBeatAttachments_sound middle second).2
  have pinnedW : (base (show CategoryOrder donor from w')).val =
      (show CategoryOrder full from w.castSucc) := by
    change (show CategoryOrder full from (show Fin 12 from map w').castSucc) =
      (show CategoryOrder full from w.castSucc)
    rw [hw]
  have compatible := (pin.beatWitness_iff w').mp (by simpa only [pinnedW] using witness)
  have inserted : (w', pin.descriptor) ∈ original227IndexedSeconds r' (p',d') :=
    mem_cachedBeatAttachments_of_admissible pin.admissible compatible
  have donorHit : x' = p' ∨ x'.castSucc = w' := by
    rcases hit with equal | atWitness
    · left
      apply Fin.castSucc_injective 11
      apply map.injective
      rw [mapX, mapP, equal]
    · right
      apply map.injective
      rw [mapX, hw]
      exact atWitness
  have marked : pin.iso (show CategoryOrder pin.order from x'.castSucc.castSucc) =
      (show CategoryOrder full from x.castSucc.castSucc) := by
    rw [pin.old]
    change (show CategoryOrder full from (show Fin 12 from map x'.castSucc).castSucc) =
      (show CategoryOrder full from x.castSucc.castSucc)
    rw [mapX]
  have donorWeak := (isWeakPoint_orderIso_iff pin.iso
    (show CategoryOrder pin.order from x'.castSucc.castSucc)).mpr (by simpa only [marked] using weak)
  have donorNotBeat : ¬ (UpBeat (show CategoryOrder pin.order from x'.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder pin.order from x'.castSucc.castSucc)) := by
    intro contrary
    exact notBeat (by simpa only [marked] using original227_beat_at_image pin.iso _ contrary)
  let targetIso : {z : CategoryOrder pin.order // z ≠ x'.castSucc.castSucc} ≃o
      {z : CategoryOrder full // z ≠ x.castSucc.castSucc} :=
    ⟨pin.iso.toEquiv.subtypeEquiv (fun z => not_congr (by
       change (z = x'.castSucc.castSucc) ↔ (pin.iso z = x.castSucc.castSucc)
       constructor
       · intro same
         exact (congrArg pin.iso same).trans marked
       · intro same
         exact pin.iso.injective (same.trans marked.symm))), pin.iso.map_rel_iff'⟩
  exact original227_floor_of_first_certificate p' x' w' donor pin.order donorHit inserted certificate
    (before.of_homeomorph (lowerSetHomeomorph pin.iso)) donorWeak donorNotBeat
    (cover.of_homeomorph (lowerSetHomeomorph targetIso))

#print axioms original227_floor_of_relabelled_first_certificate

end FiniteTopology.WeakDeletionAddSixTwoBeat

