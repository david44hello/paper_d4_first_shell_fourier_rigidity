-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.ChebPositive

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace FourierTransform ComplexConjugate

set_option autoImplicit false

theorem wave_expansion {ι : Type} [Fintype ι] {a : ℕ → ℝ} {h : ℝ → ℝ}
    (ha : coeffSigns a) (he : expansion a h) (u : ι → E4) (c : ι → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (j : ℕ) (hj : 0 < j) :
    ‖∑ i, c i‖ ^ 2 + a j * waveForm (cheb j) u c ≤ waveForm h u c := by
  let x (i k : ι) : ℝ := ⟪u i, u k⟫_ℝ
  let w (i k : ι) : ℝ := (star (c i) * c k).re
  let p (N : ℕ) (t : ℝ) : ℝ := ∑ n ∈ Finset.range N, a n * cheb n t
  have hreal (g : ℝ → ℝ) :
      waveForm g u c = ∑ i, ∑ k, w i k * g (x i k) := by
    simp only [waveForm, Complex.re_sum, w, x, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hzero : a 0 * waveForm (cheb 0) u c = ‖∑ i, c i‖ ^ 2 := by
    have hc (t : ℝ) : cheb 0 t = 1 := by
      simp [cheb, Polynomial.Chebyshev.U_zero]
    rw [ha.1, one_mul]
    calc
      waveForm (cheb 0) u c =
          (conj (∑ i, c i) * (∑ k, c k)).re := by
        rw [map_sum, Finset.sum_mul_sum]
        simp only [waveForm, Complex.star_def, hc, Complex.ofReal_one, mul_one]
      _ = ‖∑ i, c i‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
  have hpartial (N : ℕ) :
      waveForm (p N) u c =
        ∑ n ∈ Finset.range N, a n * waveForm (cheb n) u c := by
    symm
    simp only [hreal, p, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    exact mul_left_comm _ _ _
  have huni : TendstoUniformlyOn p h atTop (Set.Icc (-1 : ℝ) 1) := by
    simpa only [p, iteratedDeriv_zero] using he 0
  have hpoint (i k : ι) :
      Tendsto (fun N => p N (x i k)) atTop (𝓝 (h (x i k))) := by
    have hx : |x i k| ≤ 1 := by
      simpa only [x, hu, mul_one] using abs_real_inner_le_norm (u i) (u k)
    have hmem : x i k ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with N hN
    simpa only [dist_comm] using hN (x i k) hmem
  have hsum (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
      (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
      Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
  have hlim : Tendsto (fun N => waveForm (p N) u c) atTop
      (𝓝 (waveForm h u c)) := by
    simp only [hreal]
    refine hsum Finset.univ
      (fun i N => ∑ k, w i k * p N (x i k))
      (fun i => ∑ k, w i k * h (x i k)) ?_
    intro i _
    refine hsum Finset.univ
      (fun k N => w i k * p N (x i k))
      (fun k => w i k * h (x i k)) ?_
    intro k _
    exact (hpoint i k).const_mul (w i k)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop j] with N hN
  rw [hpartial N]
  have hsub : ({0, j} : Finset ℕ) ⊆ Finset.range N := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Finset.mem_range.mpr (hj.trans hN)
    · exact Finset.mem_range.mpr hN
  have hne : (0 : ℕ) ∉ ({j} : Finset ℕ) := by
    exact fun h0 => (ne_of_lt hj) (Finset.mem_singleton.mp h0)
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun n => a n * waveForm (cheb n) u c) hsub
    (fun n _ _ => mul_nonneg (ha.2.1 n) (cheb_positive n u c hu))
  rw [Finset.sum_insert hne, Finset.sum_singleton, hzero] at hbound
  exact hbound

end ShellRigidity

end

end
