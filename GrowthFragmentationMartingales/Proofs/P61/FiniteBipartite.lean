/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.MapWeights
public import BGW.RandomMaps.ScoopAuxEuler
public import PlanarMapsGrowthFragmentations.Peeling.FillingSubmap

@[expose] public section

open BGW.RandomMaps PlanarMapsGrowthFragmentations Function

namespace GrowthFragmentationMartingales.P61

private def flip : Equiv.Perm Bool := Equiv.swap false true

private theorem flip_apply (b : Bool) : flip b = !b := by cases b <;> decide

private def liftPerm (D : Type) :
    (Equiv.Perm D × Equiv.Perm Bool) →* Equiv.Perm (D × Bool) where
  toFun p := p.1.prodCongr p.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- If the second permutation fixes both signs after each orbit of the first,
the two-sheeted lift doubles the number of orbits. -/
private theorem orbit_card_lift {D : Type} [Finite D] (p : Equiv.Perm D) (s : Equiv.Perm Bool)
    (hs : ∀ d, s ^ Function.minimalPeriod p d = 1) :
    Nat.card (OrbitClass (liftPerm D (p, s))) = 2 * Nat.card (OrbitClass p) := by
  let L := liftPerm D (p, s)
  have hpow (d : D) (b : Bool) (n : ℕ) : (L ^ n) (d, b) = ((p ^ n) d, (s ^ n) b) := by
    rw [← map_pow]
    rfl
  let emb : OrbitClass p × Bool → OrbitClass L :=
    fun x => orbit L (Quotient.out x.1, x.2)
  have he : Function.Bijective emb := by
    constructor
    · rintro ⟨x, b⟩ ⟨y, c⟩ h
      have hh : L.SameCycle (Quotient.out x, b) (Quotient.out y, c) := Quotient.exact h
      obtain ⟨n, hn⟩ := hh.exists_nat_pow_eq
      rw [hpow] at hn
      have hxy : x = y := by
        have hcyc : p.SameCycle (Quotient.out x) (Quotient.out y) :=
          ⟨(n : ℤ), by simpa using congrArg Prod.fst hn⟩
        exact (Quotient.out_eq x).symm.trans ((Quotient.sound hcyc).trans (Quotient.out_eq y))
      subst y
      have hp : Function.IsPeriodicPt p n (Quotient.out x) := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, p.iterate_eq_pow]
        exact congrArg Prod.fst hn
      obtain ⟨k, hk⟩ := hp.minimalPeriod_dvd
      have hz : s ^ n = 1 := by rw [hk, pow_mul, hs, one_pow]
      have hbc : b = c := by simpa [hz] using congrArg Prod.snd hn
      subst c
      rfl
    · intro x
      obtain ⟨⟨d, b⟩, rfl⟩ := Quotient.mk_surjective x
      let q := orbit p d
      have hcyc : p.SameCycle (Quotient.out q) d := Quotient.exact (Quotient.out_eq q)
      obtain ⟨n, hn⟩ := hcyc.exists_nat_pow_eq
      refine ⟨(q, (s ^ n).symm b), Quotient.sound ⟨(n : ℤ), ?_⟩⟩
      rw [zpow_natCast, hpow, hn, Equiv.apply_symm_apply]
  rw [← Nat.card_congr (Equiv.ofBijective emb he), Nat.card_prod, (show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]), mul_comm]

private theorem flip_pow_even (n : ℕ) (hn : Even n) : flip ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hh : flip ^ 2 = 1 := by
    ext b
    simp [pow_two, Equiv.Perm.mul_apply, flip_apply]
  rw [← two_mul, pow_mul, hh, one_pow]

/-- Every finite planar rotation having even face degrees admits a vertex two-colouring.
If its two-sheeted cover were connected, it would have Euler characteristic four. -/
theorem finiteBMap_colouring (M : BMap) [Finite M.Dart] :
    ∃ c : M.Dart → Bool, (∀ d, c (M.edge d) = !c d) ∧ ∀ d, c (M.vertex d) = c d := by
  classical
  let D := M.Dart
  let T := M.toRootedMap
  let A : Equiv.Perm D × Equiv.Perm Bool := (T.edge, flip)
  let V : Equiv.Perm D × Equiv.Perm Bool := (T.vertex, 1)
  let H := Subgroup.closure ({A, V} : Set (Equiv.Perm D × Equiv.Perm Bool))
  let p₀ := (T.root, false)
  let a := liftPerm D A
  let v := liftPerm D V
  have hA : A ∈ H := Subgroup.subset_closure (by simp)
  have hV : V ∈ H := Subgroup.subset_closure (by simp)
  have hlift (d : D) : ∃ g ∈ H, g.1 T.root = d := by
    obtain ⟨g, hg, hd⟩ := T.connected d
    let fst := MonoidHom.fst (Equiv.Perm D) (Equiv.Perm Bool)
    have hmap : H.map fst = Subgroup.closure {T.edge, T.vertex} := by
      rw [MonoidHom.map_closure]
      congr 1
      simp [fst, A, V]
    obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.mp (hmap ▸ hg)
    exact ⟨k, hk, by change k.1 = g at hk'; rw [hk', hd]⟩
  have hcomm (s : Equiv.Perm Bool) (b : Bool) : s (!b) = !(s b) := by
    have hne : s (!b) ≠ s b := s.injective.ne (by cases b <;> decide)
    cases h₁ : s (!b) <;> cases h₂ : s b <;> simp_all
  have hnot : ¬ ∃ g ∈ H, liftPerm D g p₀ = (T.root, true) := by
    rintro ⟨g, hg, hroot⟩
    have hg₁ : g.1 T.root = T.root := congrArg Prod.fst hroot
    have hg₂ : g.2 false = true := congrArg Prod.snd hroot
    have hmap : H.map (liftPerm D) = Subgroup.closure {a, v} := by
      rw [MonoidHom.map_closure]
      congr 1
      simp [a, v]
    have hconn : RotationConnected a v := (Enumeration.rotationConnected_iff a v p₀).mpr (by
      rintro ⟨d, b⟩
      obtain ⟨k, hk, hd⟩ := hlift d
      by_cases hb : k.2 false = b
      · exact ⟨liftPerm D k, hmap ▸ Subgroup.mem_map_of_mem _ hk, Prod.ext hd hb⟩
      · refine ⟨liftPerm D (k * g), hmap ▸ Subgroup.mem_map_of_mem _ (H.mul_mem hk hg), ?_⟩
        apply Prod.ext
        · change k.1 (g.1 T.root) = d
          rwa [hg₁]
        · change k.2 (g.2 false) = b
          rw [hg₂, show true = !false by rfl, hcomm]
          exact Bool.not_eq_iff.mpr hb)
    have hv : Nat.card (OrbitClass v) = 2 * Nat.card T.Vertex :=
      orbit_card_lift T.vertex 1 (by simp)
    have hface : a.trans v = liftPerm D (T.face, flip) := by ext x <;> rfl
    have hf : Nat.card (OrbitClass (a.trans v)) = 2 * Nat.card T.Face := by
      rw [hface]
      exact orbit_card_lift T.face flip (fun d => flip_pow_even _ (M.even_degree d))
    have hEuler := card_orbitClass_add_card_orbitClass_le a v (fun x => by
      apply Prod.ext
      · exact T.edge_edge x.1
      · change flip (flip x.2) = x.2
        simp [flip_apply]) (fun x hx => T.edge_ne x.1 (congrArg Prod.fst hx)) hconn
    rw [hv, hf, Nat.card_prod, (show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card])] at hEuler
    have hd := PeelingD2.card_dart T
    have hp := (Counting.finitePlanar_of_isPlanar M.planar).2
    change Nat.card T.Vertex + Nat.card T.Face = Nat.card T.Edge + 2 at hp
    change Nat.card D = 2 * Nat.card T.Edge at hd
    omega
  let c : D → Bool := fun d => (hlift d).choose.2 false
  have hc (d : D) : ∃ g ∈ H, liftPerm D g p₀ = (d, c d) :=
    ⟨(hlift d).choose, (hlift d).choose_spec.1, Prod.ext (hlift d).choose_spec.2 rfl⟩
  have hu (d : D) (b : Bool) (g : Equiv.Perm D × Equiv.Perm Bool)
      (hg : g ∈ H) (hd : liftPerm D g p₀ = (d, b)) : c d = b := by
    by_contra hb
    obtain ⟨k, hk, hkd⟩ := hc d
    apply hnot
    refine ⟨k⁻¹ * g, H.mul_mem (H.inv_mem hk) hg, ?_⟩
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, hd]
    apply (liftPerm D k).injective
    change (liftPerm D k) ((liftPerm D k).symm (d, b)) = _
    rw [Equiv.apply_symm_apply]
    have h₁ : k.1 T.root = d := congrArg Prod.fst hkd
    have h₂ : k.2 false = c d := congrArg Prod.snd hkd
    apply Prod.ext
    · exact h₁.symm
    · change b = k.2 true
      rw [show true = !false by rfl, hcomm, h₂]
      exact Bool.eq_not_iff.mpr (Ne.symm hb)
  refine ⟨c, ?_, ?_⟩
  · intro d
    obtain ⟨g, hg, hd⟩ := hc d
    apply hu _ _ (A * g) (H.mul_mem hA hg)
    rw [map_mul, Equiv.Perm.mul_apply, hd]
    exact Prod.ext rfl (flip_apply _)
  · intro d
    obtain ⟨g, hg, hd⟩ := hc d
    apply hu _ _ (V * g) (H.mul_mem hV hg)
    rw [map_mul, Equiv.Perm.mul_apply, hd]
    rfl

open Counting in
/-- Normalize the darts of a finite project map to the carrier used by the BDG/JS bijection. -/
theorem finiteBMap_raw (M : BMap) [Finite M.Dart] :
    ∃ R : RawOrientedRootedMap (Nat.card M.Edge), M.Iso (ofRawBipartite R) := by
  let T := M.toRootedMap
  have hcard := PeelingD2.card_dart T
  let f : T.Dart ≃ Fin (2 * Nat.card T.Edge) := Finite.equivFinOfCardEq hcard
  let a := f.permCongr T.edge
  let v := f.permCongr T.vertex
  have he (d : T.Dart) : f (T.edge d) = a (f d) := by simp [a]
  have hv (d : T.Dart) : f (T.vertex d) = v (f d) := by simp [v]
  have hf (d : T.Dart) : f (T.face d) = (a.trans v) (f d) := by
    change f (T.vertex (T.edge d)) = v (a (f d))
    rw [← he, ← hv]
  have hc : RotationConnected a v := (Enumeration.rotationConnected_iff a v (f T.root)).mpr (by
    intro d
    obtain ⟨g, hg, hd⟩ := T.connected (f.symm d)
    have hmap : (Subgroup.closure {T.edge, T.vertex}).map f.permCongrHom =
        Subgroup.closure {a, v} := by
      rw [MonoidHom.map_closure]
      congr 1
      simp [a, v]
    refine ⟨f.permCongr g, hmap ▸ Subgroup.mem_map_of_mem _ hg, ?_⟩
    simp [Equiv.permCongr_apply, hd])
  obtain ⟨colour, hce, hcv⟩ := finiteBMap_colouring M
  have hplanar := (finitePlanar_of_isPlanar M.planar).2
  let R : RawOrientedRootedMap (Nat.card T.Edge) :=
    ⟨⟨a, v,
      fun d => by simp [a, Equiv.permCongr_apply, T.edge_edge],
      fun d hd => T.edge_ne (f.symm d) (f.injective (by simpa [a, Equiv.permCongr_apply] using hd)),
      ⟨colour ∘ f.symm, by intro d; simpa [a, Equiv.permCongr_apply] using hce (f.symm d),
        by intro d; simpa [v, Equiv.permCongr_apply] using hcv (f.symm d)⟩,
      hc, by
        rw [← Nat.card_congr (MapIso.cycles f hv), ← Nat.card_congr (MapIso.cycles f hf)]
        exact hplanar⟩, f T.root⟩
  exact ⟨R, f, rfl, fun d => ⟨he d, hv d⟩⟩

end GrowthFragmentationMartingales.P61
