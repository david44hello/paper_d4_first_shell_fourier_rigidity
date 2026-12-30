-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem FiniteNet.exp_bound (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) -
      Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let E (s : ℝ) := Complex.exp ((s : ℂ) * Complex.I)
  have hadd (s t : ℝ) : E s * E t = E (s + t) := by
    unfold E
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have hnorm (s : ℝ) : ‖E s‖ = 1 := by
    unfold E
    rw [Complex.norm_exp_ofReal_mul_I]
  have hdiff (s : ℝ) :
      E s - E (-s) = ((Real.sin s - Real.sin (-s) : ℝ) : ℂ) * Complex.I := by
    simp only [E, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Complex.ofReal_sub]
    ring
  let m := (a + b) / 2
  let t := (a - b) / 2
  have ha : m + t = a := by
    dsimp only [m, t]
    ring
  have hb : m + -t = b := by
    dsimp only [m, t]
    ring
  have ht : t - -t = a - b := by
    dsimp only [t]
    ring
  calc
    ‖E a - E b‖ = ‖E m * (E t - E (-t))‖ := by
      rw [mul_sub, hadd m t, hadd m (-t), ha, hb]
    _ = |Real.sin t - Real.sin (-t)| := by
      rw [norm_mul, hnorm, one_mul, hdiff, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |t - -t| := Real.abs_sin_sub_sin_le _ _
    _ = |a - b| := by rw [ht]

theorem FiniteNet.phase_bound (v u x : E4) {δ : ℝ}
    (h : u ∈ Metric.ball v δ) :
    ‖phase v x - phase u x‖ ≤ 2 * Real.pi * δ * ‖x‖ := by
  have hd : ‖v - u‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp h).le
  unfold phase
  refine (FiniteNet.exp_bound _ _).trans ?_
  rw [← mul_sub, ← inner_sub_left, abs_mul,
    abs_of_pos (show 0 < 2 * Real.pi by positivity),
    mul_assoc (2 * Real.pi) δ]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm (v - u) x).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg x))) (by positivity)

theorem FiniteNet.cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (v : Fin n → E4), (∀ i, ‖v i‖ = 1) ∧
      ∀ u : E4, u ≠ 0 → ∃ i, radialUnit u ∈ Metric.ball (v i) δ := by
  obtain ⟨s, hs, hcov⟩ := (isCompact_sphere (0 : E4) 1).elim_nhds_subcover
    (fun v => Metric.ball v δ)
    (fun v _ => Metric.ball_mem_nhds v hδ)
  let e := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).1, ?_, ?_⟩
  · intro i
    simpa only [Metric.mem_sphere, dist_zero_right] using
      hs (e.symm i).1 (e.symm i).2
  · intro u hu
    have hr : radialUnit u ∈ Metric.sphere (0 : E4) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, radialUnit, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    obtain ⟨v, hv, hmem⟩ := Set.mem_iUnion₂.mp (hcov hr)
    refine ⟨e ⟨v, hv⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hmem

theorem FiniteNet.first_cells {n : ℕ} (A : Fin n → Set E4)
    (hA : ∀ i, MeasurableSet (A i)) :
    ∃ P : Fin n → Set E4, (∀ i, MeasurableSet (P i)) ∧
      ∀ u : E4, (∃ i, u ∈ A i) →
        ∃ i, u ∈ A i ∧ u ∈ P i ∧ ∀ j, j ≠ i → u ∉ P j := by
  let P (i : Fin n) : Set E4 :=
    A i \ ⋃ j : {j : Fin n // j < i}, A j.1
  refine ⟨P, ?_, ?_⟩
  · intro i
    exact (hA i).diff
      (MeasurableSet.iUnion fun j : {j : Fin n // j < i} => hA j.1)
  · rintro u ⟨k, hk⟩
    let s : Finset (Fin n) := Finset.univ.filter fun i => u ∈ A i
    have hs : s.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let i := s.min' hs
    have hi : u ∈ A i := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hmin (j : Fin n) (hj : u ∈ A j) : i ≤ j :=
      s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    refine ⟨i, hi, ⟨hi, ?_⟩, ?_⟩
    · intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact (not_lt_of_ge (hmin j.1 hj)) j.2
    · intro j hji hj
      have hij : i < j := lt_of_le_of_ne (hmin j hj.1) hji.symm
      exact hj.2 (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)

theorem FiniteNet.approx {b : E4 → ℂ} (hi : Integrable b volume)
    (hb : ∀ u, u = 0 → b u = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Waves, ∀ x : E4,
      ‖w.value x - ∫ u, b u * phase (radialUnit u) x ∂volume‖ ≤
        (∫ u, ‖b u‖ ∂volume) * (2 * Real.pi * δ) * ‖x‖ := by
  obtain ⟨n, v, hv, hcov⟩ := FiniteNet.cover hδ
  have hr : Measurable radialUnit := by
    unfold radialUnit
    fun_prop
  let A (i : Fin n) : Set E4 := radialUnit ⁻¹' Metric.ball (v i) δ
  have hA (i : Fin n) : MeasurableSet (A i) :=
    Metric.isOpen_ball.measurableSet.preimage hr
  obtain ⟨P, hm, hp⟩ := FiniteNet.first_cells A hA
  let w : Waves := ⟨n, v, fun i => ∫ u in P i, b u ∂volume, hv⟩
  refine ⟨w, ?_⟩
  intro x
  let F (i : Fin n) (u : E4) := (P i).indicator b u * phase (v i) x
  have hF (i : Fin n) : Integrable (F i) volume := by
    have hpart : Integrable ((P i).indicator b) volume :=
      (integrable_indicator_iff (hm i)).mpr hi.integrableOn
    exact hpart.mul_const (phase (v i) x)
  have hsum (s : Finset (Fin n)) :
      Integrable (fun u => ∑ i ∈ s, F i u) volume := by
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero]
    | @insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hF i).add ih
  have hw : w.value x = ∫ u, (∑ i, F i u) ∂volume := by
    calc
      w.value x = ∑ i : Fin n, ∫ u, F i u ∂volume := by
        change (∑ i : Fin n, (∫ u in P i, b u ∂volume) * phase (v i) x) = _
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [F]
        rw [integral_mul_const, integral_indicator (hm i)]
      _ = ∫ u, (∑ i, F i u) ∂volume := by
        symm
        apply integral_finsetSum
        intro i _
        exact hF i
  have hc : Continuous (fun z : E4 => phase z x) := by
    unfold phase
    fun_prop
  have hf : Integrable (fun u => b u * phase (radialUnit u) x) volume := by
    refine hi.norm.mono'
      (hi.aestronglyMeasurable.mul (hc.measurable.comp hr).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have herr (u : E4) :
      ‖(∑ i, F i u) - b u * phase (radialUnit u) x‖ ≤
        ‖b u‖ * (2 * Real.pi * δ * ‖x‖) := by
    by_cases hz : b u = 0
    · have hzero (i : Fin n) : F i u = 0 := by
        dsimp only [F]
        by_cases hu : u ∈ P i
        · rw [Set.indicator_of_mem hu, hz, zero_mul]
        · rw [Set.indicator_of_notMem hu, zero_mul]
      simp [hzero, hz]
    have hu : u ≠ 0 := fun h => hz (hb u h)
    obtain ⟨i, hclose, hmem, hother⟩ := hp u (hcov u hu)
    have hval : (∑ j, F j u) = b u * phase (v i) x := by
      rw [Finset.sum_eq_single i]
      · dsimp only [F]
        rw [Set.indicator_of_mem hmem]
      · intro j _ hji
        dsimp only [F]
        rw [Set.indicator_of_notMem (hother j hji), zero_mul]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    rw [hval, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (FiniteNet.phase_bound (v i) (radialUnit u) x (δ := δ) hclose)
      (norm_nonneg _)
  rw [hw, ← integral_sub (hsum Finset.univ) hf]
  calc
    _ ≤ ∫ u, ‖b u‖ * (2 * Real.pi * δ * ‖x‖) ∂volume := by
      apply norm_integral_le_of_norm_le
      · exact hi.norm.mul_const _
      · exact Eventually.of_forall herr
    _ = (∫ u, ‖b u‖ ∂volume) * (2 * Real.pi * δ) * ‖x‖ := by
      rw [integral_mul_const, ← mul_assoc]

theorem wave_net {b : E4 → ℂ} (hi : Integrable b volume)
    (hb : ∀ u, u = 0 → b u = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ w : Waves, ∀ x : E4,
      ‖w.value x - ∫ u, b u * phase (radialUnit u) x ∂volume‖ ≤
        ε * ‖x‖ := by
  let M : ℝ := ∫ u, ‖b u‖ ∂volume
  have hM : 0 ≤ M := integral_nonneg fun u => norm_nonneg (b u)
  let δ := ε / (2 * Real.pi * (1 + M))
  have hden : 0 < 2 * Real.pi * (1 + M) := by positivity
  have hδ : 0 < δ := div_pos he hden
  have hmesh : M * (2 * Real.pi * δ) ≤ ε := by
    calc
      M * (2 * Real.pi * δ) ≤ (1 + M) * (2 * Real.pi * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ * (2 * Real.pi * (1 + M)) := by ring
      _ = ε := div_mul_cancel₀ ε hden.ne'
  obtain ⟨w, hw⟩ := FiniteNet.approx hi hb hδ
  exact ⟨w, fun x => (hw x).trans
    (mul_le_mul_of_nonneg_right hmesh (norm_nonneg x))⟩

end ShellRigidity

end

end
