-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.ProbeConstant

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

theorem wave_quad {h : ℝ → ℝ} {B : 𝓢(E4, ℂ)}
    (hb : multiplier h B) (w : Waves) (p : E4) :
    quadratic B w.value p = waveForm h w.u (w.amplitude p) := by
  have hreal (x : E4) : Complex.ofReal ((𝓕⁻ B) x).re = (𝓕⁻ B) x := by
    have hx := probe_fourier (multiplier_probe hb) x
    rw [hx.1]
    apply Complex.ext
    · rfl
    · exact hx.2.2.symm
  have hB (i k : Fin w.n) :
      B (w.u i - w.u k) = (h ⟪w.u i, w.u k⟫_ℝ : ℂ) := by
    have hn : ‖w.u i - w.u k‖ ≤ 2 := by
      refine (norm_sub_le (w.u i) (w.u k)).trans ?_
      rw [w.unit i, w.unit k]
      norm_num
    have hm : w.u i - w.u k ∈ Metric.closedBall (0 : E4) 2 := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hs : {ξ : E4 | B ξ = (h (1 - ‖ξ‖ ^ 2 / 2) : ℂ)} ∈
        𝓝 (w.u i - w.u k) :=
      mem_nhdsSet_iff_forall.mp hb.2.2.2 (w.u i - w.u k) hm
    have he : B (w.u i - w.u k) =
        (h (1 - ‖w.u i - w.u k‖ ^ 2 / 2) : ℂ) :=
      mem_of_mem_nhds hs
    have hd : 1 - ‖w.u i - w.u k‖ ^ 2 / 2 = ⟪w.u i, w.u k⟫_ℝ := by
      rw [norm_sub_sq_real, w.unit i, w.unit k]
      ring
    rw [he, hd]
  have hnorm (v x : E4) : ‖phase v x‖ = 1 := by
    unfold phase
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint (v : E4) :
      Integrable (fun x : E4 => (𝓕⁻ B) x * phase v x) volume := by
    have hc : Continuous (fun x : E4 => phase v x) := by
      unfold phase
      fun_prop
    refine (𝓕⁻ B).integrable.norm.mono'
      ((𝓕⁻ B).continuous.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, hnorm, mul_one, le_refl]
  have hFourier (v : E4) :
      (∫ x : E4, (𝓕⁻ B) x * phase v x ∂volume) = B (-v) := by
    have hF : (𝓕 (𝓕⁻ B)) (-v) =
        ∫ x : E4, Real.fourierChar (-⟪x, -v⟫_ℝ) • (𝓕⁻ B) x ∂volume :=
      congrFun (SchwartzMap.fourier_coe (𝓕⁻ B)) (-v)
    rw [FourierTransform.fourier_fourierInv_eq] at hF
    rw [hF]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hc : (Real.fourierChar (-⟪x, -v⟫_ℝ) : ℂ) = phase v x := by
      unfold phase
      rw [inner_neg_right, neg_neg, real_inner_comm, Real.fourierChar_apply]
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, hc, mul_comm]
  have hphase (v u x : E4) :
      phase v x * conj (phase u x) = phase (v - u) x := by
    have he : phase (v - u) x * phase u x = phase v x := by
      unfold phase
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add,
        inner_sub_left, sub_add_cancel]
    rw [← he, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hnorm, one_pow, Complex.ofReal_one, mul_one]
  have hamp (x : E4) (i : Fin w.n) :
      w.amplitude (p + x) i = w.amplitude p i * phase (w.u i) x := by
    unfold Waves.amplitude
    rw [mul_assoc]
    unfold phase
    rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  let s : Finset (Fin w.n) := Finset.univ
  let K (q : Fin w.n × Fin w.n) (x : E4) : ℂ :=
    conj (w.amplitude p q.1) * w.amplitude p q.2 *
      ((𝓕⁻ B) x * phase (w.u q.2 - w.u q.1) x)
  have hpoint (x : E4) :
      Complex.ofReal (((𝓕⁻ B) x).re * ‖w.value (p + x)‖ ^ 2) =
        ∑ q ∈ s ×ˢ s, K q x := by
    rw [Finset.sum_product, Complex.ofReal_mul, hreal,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      mul_comm (w.value (p + x)), Waves.value, map_sum,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [K]
    rw [hamp x i, hamp x k, map_mul, ← hphase]
    ring
  have hmain : Complex.ofReal (quadratic B w.value p) =
      ∑ q ∈ s ×ˢ s, ∫ x : E4, K q x ∂volume := by
    let F (z : E4) : ℝ := ((𝓕⁻ B) (z-p)).re * ‖w.value z‖ ^ 2
    have ht : (∫ x, F (p+x) ∂volume) = ∫ z, F z ∂volume :=
      MeasureTheory.integral_add_left_eq_self F p
    change Complex.ofReal (∫ z, F z ∂volume) = _
    rw [← ht]
    simp only [F, add_sub_cancel_left]
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    apply integral_finsetSum
    intro q _
    exact (hint (w.u q.2 - w.u q.1)).const_mul
      (conj (w.amplitude p q.1) * w.amplitude p q.2)
  unfold waveForm
  rw [← Complex.ofReal_re (quadratic B w.value p), hmain, Finset.sum_product]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  dsimp only [K]
  rw [integral_const_mul, hFourier, neg_sub, hB, Complex.star_def]

end ShellRigidity

end

end
