/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TiltedTreeKernel
public import GrowthFragmentationMartingales.Proofs.T42.PrefixPopulation

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Assemble samples on the tree from one root and the arrays at its
daughter addresses. -/
@[expose] def assembleTreeSamples {E : Type*} (d : E) (D : ℕ → Ulam → E) : Ulam → E :=
  fun u => match u with
    | [] => d
    | k :: v => D ((k :: v).getLast (by simp)) (k :: v).dropLast

@[simp] theorem assembleTreeSamples_nil {E : Type*} (d : E) (D : ℕ → Ulam → E) :
    assembleTreeSamples d D [] = d := rfl

@[simp] theorem assembleTreeSamples_append {E : Type*} (d : E) (D : ℕ → Ulam → E)
    (u : Ulam) (j : ℕ) :
    assembleTreeSamples d D (u ++ [j]) = D j u := by
  have h (v : Ulam) (hv : v ≠ []) :
      assembleTreeSamples d D v = D (v.getLast hv) v.dropLast := by
    cases v with
    | nil => exact (hv rfl).elim
    | cons => rfl
  rw [h _ (by simp)]
  simp

theorem measurable_assembleTreeSamples {E : Type*} [MeasurableSpace E] :
    Measurable (fun p : E × (ℕ → Ulam → E) => assembleTreeSamples p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro u
  cases u with
  | nil => exact measurable_fst
  | cons k v =>
    let j := (k :: v).getLast (by simp)
    let u' := (k :: v).dropLast
    change Measurable (fun p : E × (ℕ → Ulam → E) => p.2 j u')
    exact (measurable_pi_apply u').comp ((measurable_pi_apply j).comp measurable_snd)

/-- Combining an ordinary root with ordinary daughter subtrees gives an
ordinary iid tree. -/
theorem map_assembleTreeSamples {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    let M := Measure.infinitePi fun _ : Ulam => μ
    (μ.prod (Measure.infinitePi fun _ : ℕ => M)).map
      (fun p => assembleTreeSamples p.1 p.2) = M := by
  let M := Measure.infinitePi fun _ : Ulam => μ
  have hI : iIndepFun (fun u (W : Ulam → E) => W u) M :=
    iIndepFun_infinitePi (X := fun _ e => e) (fun _ => measurable_id)
  have hmap (u : Ulam) : M.map (fun W => W u) = μ := Measure.infinitePi_map_eval _ _
  have he := map_root_daughterRows (fun u : Ulam => measurable_pi_apply (X := fun _ : Ulam => E) u)
    hI (fun u => (hmap u).trans (hmap []).symm)
  rw [hmap []] at he
  change (μ.prod (Measure.infinitePi fun _ : ℕ => M)).map
    (fun p => assembleTreeSamples p.1 p.2) = M
  rw [← he, Measure.map_map measurable_assembleTreeSamples]
  · have hh : (fun p : E × (ℕ → Ulam → E) => assembleTreeSamples p.1 p.2) ∘
        (fun W : Ulam → E => (W [], fun j u => W (u ++ [j]))) = id := by
      funext W u
      cases u with
      | nil => rfl
      | cons k v =>
        have hn : k :: v ≠ [] := by simp
        change assembleTreeSamples (W []) (fun j u => W (u ++ [j])) (k :: v) = W (k :: v)
        rw [← List.dropLast_append_getLast hn, assembleTreeSamples_append]
    rw [hh, Measure.map_id]
  · exact (measurable_pi_apply []).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u => measurable_pi_apply (u ++ [j]))

/-- Replacing one iid row by another independent sample with the same law
preserves the complete iid row law. -/
theorem map_replaceTreeSample {E : Type*} [MeasurableSpace E]
    (M : Measure E) [IsProbabilityMeasure M] (j : ℕ) :
    let Q := Measure.infinitePi fun _ : ℕ => M
    (M.prod Q).map (fun p k => if k = j then p.1 else p.2 k) = Q := by
  classical
  let Q : Measure (ℕ → E) := Measure.infinitePi fun _ => M
  let i (k : ℕ) := if k = j then 0 else k + 1
  have hi : Function.Injective i := by
    intro k l h
    by_cases hk : k = j <;> by_cases hl : l = j <;> simp_all [i]
  let split (a : ℕ → E) := (a 0, fun k => a (k + 1))
  let update (p : E × (ℕ → E)) (k : ℕ) := if k = j then p.1 else p.2 k
  have hs : Measurable split := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun k => measurable_pi_apply (k + 1))
  have hu : Measurable update := measurable_pi_iff.mpr fun k => by
    by_cases hk : k = j
    · simp [update, hk, measurable_fst]
    · simp only [update, hk, ite_false]
      exact (measurable_pi_apply k).comp measurable_snd
  have he : update ∘ split = fun a k => a (i k) := by
    funext a k
    by_cases hk : k = j <;> simp [update, split, i, hk]
  change (M.prod Q).map update = Q
  rw [← map_iid_headTail M, Measure.map_map hu hs, he,
    Measure.map_infinitePi_infinitePi_of_inj hi]

/-- The selected first rank prepends the leaf's next daughter coordinates. -/
@[expose] def prependTag (j : ℕ) (ℓ : ℕ → ℕ) : ℕ → ℕ
  | 0 => j
  | n + 1 => ℓ n

theorem measurable_prependTag : Measurable (fun p : ℕ × (ℕ → ℕ) => prependTag p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

@[simp] theorem leafAncestor_prependTag (j : ℕ) (ℓ : ℕ → ℕ) (n : ℕ) :
    leafAncestor (prependTag j ℓ) (n + 1) = leafAncestor ℓ n ++ [j] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leafAncestor_succ, ih, leafAncestor_succ]
    rfl

end GrowthFragmentationMartingales.N21
