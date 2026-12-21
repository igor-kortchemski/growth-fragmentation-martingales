/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.Ladder

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Probability RealWalk

private theorem ae_ascent_height_mem (ν : ProbabilityMeasure ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (h : firstLadderLaw ν Sᶜ = 0) (n : ℕ) :
    ∀ᵐ z ∂(iidLaw ν : Measure (ℕ → ℝ)), z ∈ firstAscentAt n → partialSum z n ∈ S := by
  rw [firstLadderLaw, Measure.sum_apply _ hS.compl, ENNReal.tsum_eq_zero] at h
  have hn := h n
  rw [ascentSlice, Measure.map_apply (measurable_partialSum n) hS.compl] at hn
  have he : ∀ᵐ z ∂((iidLaw ν : Measure (ℕ → ℝ)).restrict (firstAscentAt n)),
      partialSum z n ∈ S := ae_iff.mpr hn
  exact (ae_restrict_iff' (measurableSet_firstAscentAt n)).mp he

private theorem partialSum_succ_shift_one (z : ℕ → ℝ) (n : ℕ) :
    partialSum z (n + 1) = z 0 + partialSum (shift 1 z) n := by
  rw [Nat.add_comm n 1, partialSum_add, blockSum_eq_partialSum_shift]
  simp [partialSum]

private theorem map_head_shift (ν : ProbabilityMeasure ℝ) :
    (iidLaw ν : Measure (ℕ → ℝ)).map (fun z => (z 0, shift 1 z)) =
      (ν : Measure ℝ).prod (iidLaw ν : Measure (ℕ → ℝ)) := by
  have h := (indepFun_prefix_shift ν 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id
  have he := h.map_prod_eq_prod_map_map (measurable_pi_apply (0 : ℕ)).aemeasurable
    (measurable_shift 1).aemeasurable
  change Measure.map (fun z => (z 0, shift 1 z)) (iidLaw ν : Measure (ℕ → ℝ)) =
    (Measure.map (fun z => z 0) (iidLaw ν : Measure (ℕ → ℝ))).prod
      ((iidLaw ν : Measure (ℕ → ℝ)).map (shift 1)) at he
  rwa [map_coord, iidLaw_map_shift] at he

private theorem measure_constant_prefix_pos (ν : ProbabilityMeasure ℝ) {v : ℝ}
    (hv : 0 < (ν : Measure ℝ) {v}) (n : ℕ) :
    0 < (iidLaw ν : Measure (ℕ → ℝ)) (Set.pi (↑(Finset.range n) : Set ℕ) (fun _ => {v})) := by
  rw [coe_iidLaw]
  have he := Measure.infinitePi_pi (μ := fun _ : ℕ => (ν : Measure ℝ))
    (s := Finset.range n) (t := fun _ : ℕ => ({v} : Set ℝ))
    (fun _ _ => measurableSet_singleton v)
  exact he.symm ▸ (pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => hv.ne'))

private theorem partialSum_constant_prefix {z : ℕ → ℝ} {v : ℝ} {n : ℕ}
    (hz : z ∈ Set.pi (↑(Finset.range n) : Set ℕ) (fun _ => {v})) {j : ℕ} (hj : j ≤ n) :
    partialSum z j = (j : ℝ) * v := by
  have he (k : ℕ) (hk : k ∈ Finset.range j) : z k = v :=
    hz k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hj))
  rw [partialSum, Finset.sum_congr rfl he]
  simp

private theorem ae_ascent_mem_const_tail (ν : ProbabilityMeasure ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (h : firstLadderLaw ν Sᶜ = 0)
    {v : ℝ} (hv : 0 < (ν : Measure ℝ) {v}) (n : ℕ) :
    ∀ᵐ x ∂(ν : Measure ℝ), (0 < x + n * v) → (∀ j : ℕ, j < n → x + j * v ≤ 0) →
      x + n * v ∈ S := by
  let R (p : ℝ × (ℕ → ℝ)) : Prop :=
    (0 < p.1 + partialSum p.2 n) →
      (∀ j < n, p.1 + partialSum p.2 j ≤ 0) → p.1 + partialSum p.2 n ∈ S
  have hR : MeasurableSet {p | R p} := by
    have ht (j : ℕ) : Measurable (fun p : ℝ × (ℕ → ℝ) => p.1 + partialSum p.2 j) :=
      measurable_fst.add ((measurable_partialSum j).comp measurable_snd)
    have he : {p | R p} = ({p | 0 < p.1 + partialSum p.2 n} ∩ ⋂ j : ℕ, ⋂ _ : j < n,
      {p | p.1 + partialSum p.2 j ≤ 0})ᶜ ∪ (fun p => p.1 + partialSum p.2 n) ⁻¹' S := by
      classical
      ext p
      simp only [R, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter, mem_preimage]
      tauto
    rw [he]
    exact ((measurableSet_lt measurable_const (ht n)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (ht j) measurable_const)).compl.union (hS.preimage (ht n))
  have hs : ∀ᵐ z ∂(iidLaw ν : Measure (ℕ → ℝ)), R (z 0, shift 1 z) := by
    filter_upwards [ae_ascent_height_mem ν hS h (n + 1)] with z hz
    intro hp hbefore
    have ht : z ∈ firstAscentAt (n + 1) := by
      refine ⟨?_, ?_⟩
      · rw [partialSum_succ_shift_one]; exact hp
      · intro j hj
        cases j with
        | zero => simp [partialSum]
        | succ k =>
          rw [partialSum_succ_shift_one]
          exact hbefore k (by omega)
    rw [← partialSum_succ_shift_one]
    exact hz ht
  have hprod := (ae_map_iff ((measurable_pi_apply (0 : ℕ)).prodMk
    (measurable_shift 1)).aemeasurable hR).mpr hs
  rw [map_head_shift, Measure.ae_prod_iff_ae_ae hR] at hprod
  filter_upwards [hprod] with x hx hxn hprev
  let C : Set (ℕ → ℝ) := Set.pi (↑(Finset.range n) : Set ℕ) (fun _ => {v})
  have hC : 0 < (iidLaw ν : Measure (ℕ → ℝ)) C := measure_constant_prefix_pos ν hv n
  by_contra hn
  have hnull := ae_iff.mp hx
  refine hC.ne' (measure_mono_null (t := {z | ¬ R (x, z)}) ?_ hnull)
  intro z hz hRz
  apply hn
  have he : partialSum z n = (n : ℝ) * v := partialSum_constant_prefix hz (le_refl n)
  rw [← he]
  apply hRz
  · rw [he]; exact hxn
  · intro j hj
    rw [partialSum_constant_prefix hz hj.le]
    exact hprev j hj

/-- A signed non-arithmetic law charging positive increments has a non-lattice strict
ascending ladder height. -/
theorem firstLadderLaw_nonLattice (ν : ProbabilityMeasure ℝ)
    (hpos : 0 < (ν : Measure ℝ) (Ioi 0))
    (hnon : ∀ b : ℝ, 0 < b → 0 < (ν : Measure ℝ) (range fun k : ℤ => (k : ℝ) * b)ᶜ) :
    IsNonLattice (firstLadderLaw ν) := by
  intro b hb
  by_contra! h
  have hz : firstLadderLaw ν (scaledNats b)ᶜ = 0 := nonpos_iff_eq_zero.mp h
  have hS : MeasurableSet (scaledNats b) := (countable_range _).measurableSet
  have hfirst := ae_ascent_height_mem ν hS hz 1
  have hone (z : ℕ → ℝ) : partialSum z 1 = z 0 := by simp [partialSum]
  have hcoords : ∀ᵐ z ∂(iidLaw ν : Measure (ℕ → ℝ)), 0 < z 0 → z 0 ∈ scaledNats b := by
    filter_upwards [hfirst] with z hpath hpos
    rw [← hone z]
    exact hpath ⟨by rwa [hone], fun j hj => by
      have : j = 0 := by omega
      simp [this, partialSum]⟩
  have hmeas : MeasurableSet {x : ℝ | 0 < x → x ∈ scaledNats b} := by
    have he : {x : ℝ | 0 < x → x ∈ scaledNats b} = (Ioi 0)ᶜ ∪ scaledNats b := by
      classical
      ext x
      simp [imp_iff_not_or]
    rw [he]
    exact measurableSet_Ioi.compl.union hS
  have hcoord : Measurable (fun z : ℕ → ℝ => z 0) := measurable_pi_apply 0
  have hae := (ae_map_iff hcoord.aemeasurable hmeas).mpr hcoords
  rw [map_coord] at hae
  let A (k : ℕ) := {x : ℝ | 0 < x ∧ x = (k : ℝ) * b}
  have hcover : (Ioi 0 : Set ℝ) =ᵐ[(ν : Measure ℝ)] ⋃ k, A k := by
    filter_upwards [hae] with x hx
    apply propext
    constructor
    · intro hxp
      obtain ⟨k, hk⟩ := hx hxp
      exact mem_iUnion.mpr ⟨k, hxp, hk.symm⟩
    · intro hxp
      obtain ⟨k, hk⟩ := mem_iUnion.mp hxp
      exact hk.1
  have hApos : ∃ k, 0 < (ν : Measure ℝ) (A k) := by
    by_contra! hn
    have hzero := measure_iUnion_null_iff.mpr (fun k => nonpos_iff_eq_zero.mp (hn k))
    exact hpos.ne' ((measure_congr hcover).trans hzero)
  obtain ⟨k, hk⟩ := hApos
  let v : ℝ := (k : ℝ) * b
  have hv : 0 < v := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hk.ne'
    exact (show x = v from hx.2) ▸ hx.1
  have hatom : 0 < (ν : Measure ℝ) {v} :=
    hk.trans_le (measure_mono (s := A k) (t := {v}) (fun x hx => hx.2))
  have hpaths := ae_all_iff.mpr (fun n => ae_ascent_mem_const_tail ν hS hz hatom n)
  have hall : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ range (fun j : ℤ => (j : ℝ) * b) := by
    classical
    filter_upwards [hpaths] with x hx
    have he : ∃ n : ℕ, 0 < x + n * v := by
      obtain ⟨n, hn⟩ := exists_nat_gt (-x / v)
      exact ⟨n, by linarith [(div_lt_iff₀ hv).mp hn]⟩
    let n := Nat.find he
    have hmin (j : ℕ) (hj : j < n) : x + j * v ≤ 0 :=
      le_of_not_gt (Nat.find_min he hj)
    obtain ⟨l, hl⟩ := hx n (Nat.find_spec he) hmin
    refine ⟨(l : ℤ) - (n : ℤ) * (k : ℤ), ?_⟩
    push_cast
    dsimp [v] at hl
    linarith [show ((l : ℝ) - (n : ℝ) * k) * b = (l : ℝ) * b - (n : ℝ) * ((k : ℝ) * b) by ring]
  exact (hnon b hb).ne' (ae_iff.mp hall)

end GrowthFragmentationMartingales.N22
