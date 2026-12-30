-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import FirstShell.Defs
public import ShellRigidity.Kernels
public import ShellRigidity.ChebGrowth

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private def chebDerivativeTerm (a : ℕ → ℝ) (k j : ℕ) (t : ℝ) : ℝ :=
  a j * iteratedDeriv k (cheb j) t

private lemma cheb_iterated_polynomial (k j : ℕ) :
    ∃ p : Polynomial ℝ, iteratedDeriv k (cheb j) = fun t => p.eval t := by
  induction k with
  | zero =>
    refine ⟨Polynomial.Chebyshev.U ℝ (j : ℤ), ?_⟩
    funext t
    simp only [iteratedDeriv_zero, cheb]
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext t
    exact (p.hasDerivAt t).deriv

private lemma hasDerivAt_chebDerivativeTerm (a : ℕ → ℝ) (k j : ℕ) (t : ℝ) :
    HasDerivAt (chebDerivativeTerm a k j) (chebDerivativeTerm a (k + 1) j t) t := by
  have hd : HasDerivAt (iteratedDeriv k (cheb j))
      (iteratedDeriv (k + 1) (cheb j) t) t := by
    obtain ⟨p, hp⟩ := cheb_iterated_polynomial k j
    rw [iteratedDeriv_succ, hp]
    exact (p.hasDerivAt t).differentiableAt.hasDerivAt
  exact hd.const_mul (a j)

private lemma hasDerivAt_cheb_partial (a : ℕ → ℝ) (k n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => ∑ j ∈ Finset.range n, chebDerivativeTerm a k j x)
      (∑ j ∈ Finset.range n, chebDerivativeTerm a (k + 1) j t) t := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hasDerivAt_chebDerivativeTerm a k n t)

private lemma iteratedDeriv_cheb_partial (a : ℕ → ℝ) (k n : ℕ) :
    iteratedDeriv k (fun t : ℝ => ∑ j ∈ Finset.range n, a j * cheb j t) =
      fun t => ∑ j ∈ Finset.range n, chebDerivativeTerm a k j t := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero, chebDerivativeTerm]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (hasDerivAt_cheb_partial a k n t).deriv

private lemma cheb_derivative_majorant {a : ℕ → ℝ}
    (hc : ∀ R : ℝ, 1 < R → Summable (fun n => |a n| * R ^ n)) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ j : ℕ, ∀ t ∈ Set.Ioo (-2 : ℝ) 2, ‖chebDerivativeTerm a k j t‖ ≤ u j := by
  obtain ⟨A, R, _, hR, hbound⟩ := cheb_growth k
  refine ⟨fun j => A * (|a j| * R ^ j), (hc R hR).mul_left A, ?_⟩
  intro j t ht
  dsimp only
  rw [chebDerivativeTerm, Real.norm_eq_abs, abs_mul, mul_left_comm A]
  exact mul_le_mul_of_nonneg_left
    (hbound j t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg (a j))

private lemma summable_cheb_derivative {a : ℕ → ℝ}
    (hc : ∀ R : ℝ, 1 < R → Summable (fun n => |a n| * R ^ n))
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) :
    Summable (fun j => chebDerivativeTerm a k j t) := by
  obtain ⟨u, hu, hbound⟩ := cheb_derivative_majorant hc k
  exact Summable.of_norm_bounded hu (fun j => hbound j t ht)

private lemma hasDerivAt_cheb_series {a : ℕ → ℝ}
    (hc : ∀ R : ℝ, 1 < R → Summable (fun n => |a n| * R ^ n))
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun x => ∑' j, chebDerivativeTerm a k j x)
      (∑' j, chebDerivativeTerm a (k + 1) j t) t := by
  obtain ⟨u, hu, hbound⟩ := cheb_derivative_majorant hc (k + 1)
  have hopen : IsOpen (Set.Ioo (-2 : ℝ) 2) := isOpen_Ioo
  have hconn : IsPreconnected (Set.Ioo (-2 : ℝ) 2) := isPreconnected_Ioo
  have hd : ∀ j : ℕ, ∀ x ∈ Set.Ioo (-2 : ℝ) 2,
      HasDerivAt (chebDerivativeTerm a k j)
        (chebDerivativeTerm a (k + 1) j x) x :=
    fun j x _ => hasDerivAt_chebDerivativeTerm a k j x
  have hsum := summable_cheb_derivative hc k ht
  apply hasDerivAt_tsum_of_isPreconnected
  all_goals
    first
    | exact hu
    | exact hopen
    | exact hconn
    | exact hd
    | exact hbound
    | exact ht
    | exact hsum

private lemma iteratedDeriv_eq_cheb_series {a : ℕ → ℝ} {h : ℝ → ℝ}
    (hc : ∀ R : ℝ, 1 < R → Summable (fun n => |a n| * R ^ n))
    (hs : ∀ t : ℝ, HasSum (fun n => a n * cheb n t) (h t))
    (k : ℕ) :
    ∀ t ∈ Set.Ioo (-2 : ℝ) 2,
      iteratedDeriv k h t = ∑' j, chebDerivativeTerm a k j t := by
  induction k with
  | zero =>
    intro t _
    simpa only [iteratedDeriv_zero, chebDerivativeTerm] using (hs t).tsum_eq.symm
  | succ k ih =>
    intro t ht
    have heq : iteratedDeriv k h =ᶠ[𝓝 t]
        (fun x => ∑' j, chebDerivativeTerm a k j x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact ih x hx
    rw [iteratedDeriv_succ]
    exact ((hasDerivAt_cheb_series hc k ht).congr_of_eventuallyEq heq).deriv

private lemma cheb_series_tail_bound {f u : ℕ → ℝ}
    (hu : Summable u) (hb : ∀ j, ‖f j‖ ≤ u j) (n : ℕ) :
    dist (∑' j, f j) (∑ j ∈ Finset.range n, f j) ≤
      (∑' j, u j) - ∑ j ∈ Finset.range n, u j := by
  have hf : Summable f := Summable.of_norm_bounded hu hb
  have hinj : Function.Injective (fun j : ℕ => j + n) :=
    fun _ _ h => Nat.add_right_cancel h
  have hfn : Summable (fun j => ‖f (j + n)‖) :=
    (hf.comp_injective hinj).norm
  have hun : Summable (fun j => u (j + n)) :=
    hu.comp_injective hinj
  rw [dist_eq_norm, ← hf.sum_add_tsum_nat_add n, ← hu.sum_add_tsum_nat_add n,
    add_sub_cancel_left, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hfn).trans
    (Summable.tsum_le_tsum (fun j => hb (j + n)) hfn hun)

theorem smooth_expansion {a : ℕ → ℝ} {h : ℝ → ℝ}
    (hc : ∀ R : ℝ, 1 < R → Summable (fun n => |a n| * R ^ n))
    (hs : ∀ t : ℝ, HasSum (fun n => a n * cheb n t) (h t)) :
    expansion a h := by
  intro k
  obtain ⟨u, hu, hbound⟩ := cheb_derivative_majorant hc k
  have hlim : Tendsto (fun n : ℕ =>
      (∑' j, u j) - ∑ j ∈ Finset.range n, u j) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j, u j)).sub hu.hasSum.tendsto_sum_nat
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  have ht' : t ∈ Set.Ioo (-2 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htail := cheb_series_tail_bound
    (f := fun j => chebDerivativeTerm a k j t) hu
    (fun j => hbound j t ht') n
  simp only [iteratedDeriv_cheb_partial, iteratedDeriv_eq_cheb_series hc hs k t ht']
  simpa only [dist_comm] using lt_of_le_of_lt htail hn

end ShellRigidity
