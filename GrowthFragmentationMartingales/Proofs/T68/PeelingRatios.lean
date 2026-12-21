/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PeelingCylinder
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryEndpoint

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- The perimeter weight for the locally largest choice in the unpointed law. -/
@[expose] noncomputable def ordinaryWeight (q : ℕ → ℝ≥0) (γ : ℝ) (p : ℕ) : ℝ :=
  (partWfull q p).toReal * γ ^ p

private theorem disk_ne_top {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (p : ℕ) :
    partWfull q p ≠ ⊤ := by
  cases p with
  | zero => simp [partWfull]
  | succ p => exact partWfull_ne_top hq (Nat.succ_pos p)

private theorem ordinaryWeight_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (p : ℕ) : 0 < ordinaryWeight q γ p := by
  have hw : 0 < partWfull q p := by
    cases p with
    | zero => simp [partWfull]
    | succ p => exact partWfull_pos hq (Nat.succ_pos p)
  exact mul_pos (ENNReal.toReal_pos hw.ne' (disk_ne_top hq p)) (pow_pos hq.2.2.1 _)

/-- The face-discovery factor is the positive part of the reference step law
times the ratio of the two perimeter weights. -/
theorem discovery_reference_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (p k : ℕ) :
    (q (k + 1) : ℝ≥0∞) * partWfull q (p + k) / partWfull q p =
      ENNReal.ofReal (stepLaw q γ k * (ordinaryWeight q γ (p + k) / ordinaryWeight q γ p)) := by
  have hγ := hq.2.2.1
  have hw : 0 < (partWfull q p).toReal := by
    have H := ordinaryWeight_pos hq p
    unfold ordinaryWeight at H
    exact pos_of_mul_pos_left H (pow_nonneg hγ.le _)
  have he : stepLaw q γ k * (ordinaryWeight q γ (p + k) / ordinaryWeight q γ p) =
      (q (k + 1) : ℝ) * (partWfull q (p + k)).toReal / (partWfull q p).toReal := by
    simp only [stepLaw, Int.natCast_nonneg, ite_true, Int.toNat_natCast, zpow_neg, zpow_natCast,
      ordinaryWeight, pow_add]
    field_simp [hw.ne', (pow_pos hγ p).ne', (pow_pos hγ k).ne']
  rw [he, ENNReal.ofReal_div_of_pos hw, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_toReal (disk_ne_top hq _), ENNReal.ofReal_toReal (disk_ne_top hq _)]
  simp

/-- The factor for one specified orientation of a gluing uses half the mass
of the negative reference step. -/
theorem gluing_reference_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (p' discarded : ℕ) :
    partWfull q discarded * partWfull q p' / partWfull q (p' + discarded + 1) =
      ENNReal.ofReal ((stepLaw q γ (Int.negSucc discarded) / 2) *
        (ordinaryWeight q γ p' / ordinaryWeight q γ (p' + discarded + 1))) := by
  have hγ := hq.2.2.1
  let p := p' + discarded + 1
  have hw : 0 < (partWfull q p).toReal := by
    have H := ordinaryWeight_pos hq p
    unfold ordinaryWeight at H
    exact pos_of_mul_pos_left H (pow_nonneg hγ.le _)
  have hneg : ¬ (0 : ℤ) ≤ Int.negSucc discarded := by omega
  have hidx : (-1 - Int.negSucc discarded).toNat = discarded := by omega
  have hexp : -(Int.negSucc discarded) = ((discarded + 1 : ℕ) : ℤ) := by omega
  have he : (stepLaw q γ (Int.negSucc discarded) / 2) *
        (ordinaryWeight q γ p' / ordinaryWeight q γ p) =
      (partWfull q discarded).toReal * (partWfull q p').toReal / (partWfull q p).toReal := by
    simp only [stepLaw, ite_eq_right hneg, hidx, hexp, zpow_natCast, ordinaryWeight, p, pow_add,
      pow_one]
    field_simp [hw.ne', hγ.ne', (pow_pos hγ p').ne', (pow_pos hγ discarded).ne']
  change _ = ENNReal.ofReal ((stepLaw q γ (Int.negSucc discarded) / 2) *
    (ordinaryWeight q γ p' / ordinaryWeight q γ p))
  rw [he, ENNReal.ofReal_div_of_pos hw, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (disk_ne_top hq _), ENNReal.ofReal_toReal (disk_ne_top hq _),
    ENNReal.ofReal_toReal (disk_ne_top hq _)]

theorem faceDeg_eq_period (m : BMap) (d : m.Dart) :
    m.faceDeg (m.leftFace d) = Function.minimalPeriod m.face d := by
  let p := Function.minimalPeriod m.face d
  let f (i : Fin p) : {a : m.Dart // m.leftFace a = m.leftFace d} :=
    ⟨(m.face ^ (i : ℕ)) d, Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm⟩
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
    simpa only [f, Equiv.Perm.coe_pow] using congrArg Subtype.val h
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨n, hn, he⟩ := P63.exists_face_pow a.property
    exact ⟨⟨n, hn⟩, Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm.trans (Nat.card_fin p)

/-- The ordinary discovery cylinder has the reference increment mass times the
endpoint weight ratio. The increment is half the newly revealed degree minus one. -/
theorem discovery_cylinder_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {l r : List (List m.Dart)} {cy : List m.Dart}
    (hc : (A.explore m n).holes = l ++ cy :: r) (hm : d ∈ cy)
    (hf : m.leftFace d ∉ (A.explore m n).faces)
    {p k : ℕ} (hcy : cy.length = 2 * p) (hface : m.faceDeg (m.leftFace d) = 2 * (k + 1)) :
    cylinderMass q ℓ A m (n + 1) = cylinderMass q ℓ A m n *
      ENNReal.ofReal (stepLaw q γ k * (ordinaryWeight q γ (p + k) / ordinaryWeight q γ p)) := by
  classical
  have hper := faceDeg_eq_period m d
  have hlen : (after d cy).length + 1 = cy.length := by
    have H := congrArg List.length (cons_after hm)
    simpa only [List.length_cons, List.length_rotate, Nat.add_comm] using H
  have hw : cy.length / 2 = p := by omega
  rw [cylinderMass_succ_factor hq A hp hd hc hm, discoveryWeight, ite_eq_right hf, peelHole,
    ite_eq_right hf, holeProduct]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_append,
    List.length_map, List.length_range, hface, hw]
  have he : (Function.minimalPeriod m.face d - 1 + (after d cy).length) / 2 = p + k := by omega
  have he' : (2 * (k + 1)) / 2 = k + 1 := by omega
  rw [he, he', discovery_reference_ratio hq]

private theorem holeProduct_filter_nonempty {D : Type*} (q : ℕ → ℝ≥0)
    (l : List (List D)) : holeProduct q (l.filter (· ≠ [])) = holeProduct q l := by
  classical
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c with
    | nil =>
      simp only [List.filter_cons, ne_self_iff_false, decide_false, Bool.false_eq_true, ite_false]
      rw [ih]
      simp [holeProduct, partWfull]
    | cons d c =>
      rw [List.filter_cons, ite_eq_left (show decide (d :: c ≠ []) = true from
        decide_eq_true (by intro h; cases h))]
      simp only [holeProduct, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]

/-- The probability of an ordinary gluing cylinder, with the two orientations
distinguished by the two lists in their actual boundary order. -/
private theorem gluing_cylinder_factor {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {l r : List (List m.Dart)} {cy : List m.Dart}
    (hc : (A.explore m n).holes = l ++ cy :: r) (hm : d ∈ cy)
    (hf : m.leftFace d ∈ (A.explore m n).faces)
    (hop : m.edge d ∈ after d cy) {a b : ℕ}
    (ha : ((after d cy).takeWhile (fun x => decide (x ≠ m.edge d))).length = 2 * a)
    (hb : ((after d cy).dropWhile (fun x => decide (x ≠ m.edge d)) |>.drop 1).length = 2 * b) :
    cylinderMass q ℓ A m (n + 1) = cylinderMass q ℓ A m n *
      (partWfull q a * partWfull q b / partWfull q (a + b + 1)) := by
  classical
  have H := congrArg List.length (P63.split_arc_at hop)
  have hc' := congrArg List.length (cons_after hm)
  simp only [List.length_append, List.length_cons, ha, hb] at H
  simp only [List.length_cons, List.length_rotate] at hc'
  have hcy : cy.length / 2 = a + b + 1 := by omega
  rw [cylinderMass_succ_factor hq A hp hd hc hm, discoveryWeight, ite_eq_left hf,
    peelHole, ite_eq_left hf, holeProduct_filter_nonempty]
  simp only [holeProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
    ha, hb, hcy, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]


/-- The two gluing orientations have mass `ν(-j)/2` times the appropriate
endpoint ratio, where `j` is one plus the discarded half-perimeter. -/
theorem gluing_cylinder_ratios {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {l r : List (List m.Dart)} {cy : List m.Dart}
    (hc : (A.explore m n).holes = l ++ cy :: r) (hm : d ∈ cy)
    (hf : m.leftFace d ∈ (A.explore m n).faces)
    (hop : m.edge d ∈ after d cy) {a b : ℕ}
    (ha : ((after d cy).takeWhile (fun x => decide (x ≠ m.edge d))).length = 2 * a)
    (hb : ((after d cy).dropWhile (fun x => decide (x ≠ m.edge d)) |>.drop 1).length = 2 * b) :
    cylinderMass q ℓ A m (n + 1) = cylinderMass q ℓ A m n *
      ENNReal.ofReal ((stepLaw q γ (Int.negSucc b) / 2) *
        (ordinaryWeight q γ a / ordinaryWeight q γ (a + b + 1))) ∧
    cylinderMass q ℓ A m (n + 1) = cylinderMass q ℓ A m n *
      ENNReal.ofReal ((stepLaw q γ (Int.negSucc a) / 2) *
        (ordinaryWeight q γ b / ordinaryWeight q γ (a + b + 1))) := by
  rw [gluing_cylinder_factor hq A hp hd hc hm hf hop ha hb]
  constructor
  · rw [mul_comm (partWfull q a) (partWfull q b), gluing_reference_ratio hq]
  · simpa only [Nat.add_comm a b] using congrArg (cylinderMass q ℓ A m n * ·)
      (gluing_reference_ratio hq b a)

/-- Telescoping the ordinary Boltzmann exploration factors along a finite
sequence of discovered faces and oriented gluings on one tracked branch. -/
theorem cylinderMass_path_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (A : EdgePeelingAlgorithm) (m : BMap) (start len : ℕ)
    (p : ℕ → ℕ) (rate : ℕ → ℝ) (hrate : ∀ i < len, 0 ≤ rate i)
    (hstep : ∀ i < len, cylinderMass q ℓ A m (start + (i + 1)) =
      cylinderMass q ℓ A m (start + i) * ENNReal.ofReal
        (rate i * (ordinaryWeight q γ (p (i + 1)) / ordinaryWeight q γ (p i)))) :
    cylinderMass q ℓ A m (start + len) = cylinderMass q ℓ A m start *
      (∏ i ∈ Finset.range len, ENNReal.ofReal (rate i)) *
      ENNReal.ofReal (ordinaryWeight q γ (p len) / ordinaryWeight q γ (p 0)) := by
  induction len with
  | zero =>
    simp [(ordinaryWeight_pos hq (p 0)).ne']
  | succ len ih =>
    have hlen : len < len.succ := Nat.lt_succ_self _
    have hprev : ∀ i < len, i < len.succ := fun _ h => Nat.lt_trans h hlen
    rw [hstep len hlen, ih (fun i hi => hrate i (hprev i hi)) (fun i hi => hstep i (hprev i hi)),
      Finset.prod_range_succ, ENNReal.ofReal_mul (hrate len hlen)]
    have he : ordinaryWeight q γ (p len) / ordinaryWeight q γ (p 0) *
        (ordinaryWeight q γ (p (len + 1)) / ordinaryWeight q γ (p len)) =
      ordinaryWeight q γ (p (len + 1)) / ordinaryWeight q γ (p 0) := by
      field_simp [(ordinaryWeight_pos hq (p len)).ne', (ordinaryWeight_pos hq (p 0)).ne']
    rw [← he, ENNReal.ofReal_mul (div_nonneg (ordinaryWeight_pos hq _).le
      (ordinaryWeight_pos hq _).le)]
    ring

end GrowthFragmentationMartingales.T68
