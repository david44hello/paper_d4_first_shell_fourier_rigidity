-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Fourier
public import Cell.Lattices

@[expose] public section

/-!
# Physical localization by the phase cost

Three coordinate vectors and the all-positive half-sign vector form a basis
of the dual lattice. Rounding the four corresponding scalar products gives
a checkerboard point directly. The sine bound on a half-period gives a
global quadratic estimate, which we integrate on the observation ball.
-/

namespace Cell
open MeasureTheory Metric
open scoped RealInnerProductSpace Real

/-- A single cosine deficit controls the squared error of rounding to the
nearest integer, including at the endpoints of a period. -/
theorem round_error_le_cosineDeficit (z u : X) :
    8 * (⟪z, u⟫ - round ⟪z, u⟫) ^ 2 ≤ cosineDeficit u z := by
  rw [cosineDeficit, real_inner_comm z u]
  set x := ⟪z, u⟫
  let t := π * (x - round x)
  have ht : |t| ≤ π / 2 := by
    unfold t
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le).trans_eq (by ring)
  have hs : 2 * |x - round x| ≤ |Real.sin t| := by
    refine le_trans (le_of_eq ?_) (Real.mul_abs_le_abs_sin ht)
    dsimp [t]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  rw [← Real.cos_sub_int_mul_two_pi (2 * π * x) (round x),
    show 2 * π * x - ↑(round x) * (2 * π) = 2 * t by dsimp [t]; ring,
    Real.cos_two_mul']
  linarith only [hsq, Real.sin_sq_add_cos_sq t]

private theorem fourth_coordinate_bound (a b c d : ℝ) :
    a ^ 2 + b ^ 2 + c ^ 2 + (2 * d - a - b - c) ^ 2 ≤
      8 * a ^ 2 + 8 * b ^ 2 + 8 * c ^ 2 + 8 * d ^ 2 := by
  linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    sq_nonneg (2 * a + d), sq_nonneg (2 * b + d), sq_nonneg (2 * c + d), sq_nonneg d]

/-- Round the first three coordinates and half the sum. Solving for the
last coordinate enforces even parity for every choice of rounding. -/
theorem infDist_sq_le_four_cosineDeficits (z : X) :
    infDist z L ^ 2 ≤ cosineDeficit (signedAxis (0, true)) z +
      cosineDeficit (signedAxis (1, true)) z + cosineDeficit (signedAxis (2, true)) z +
      cosineDeficit (halfSigns fun _ => true) z := by
  let n (i : Fin 4) := round (z i)
  let m := round ((∑ i, z i) / 2)
  let p : X := WithLp.toLp 2 ![(n 0 : ℝ), n 1, n 2, 2 * (m : ℝ) - n 0 - n 1 - n 2]
  have hp : p ∈ L := by
    constructor
    · intro i
      fin_cases i
      · exact ⟨n 0, rfl⟩
      · exact ⟨n 1, rfl⟩
      · exact ⟨n 2, rfl⟩
      · exact ⟨2 * m - n 0 - n 1 - n 2, by simp [p]⟩
    · exact ⟨m, by simp [p, Fin.sum_univ_four]⟩
  have ha (i : Fin 4) : 8 * (z i - n i) ^ 2 ≤ cosineDeficit (signedAxis (i, true)) z := by
    simpa [inner_signedAxis, signValue, n] using
      round_error_le_cosineDeficit z (signedAxis (i, true))
  have hb : 8 * ((∑ i, z i) / 2 - m) ^ 2 ≤ cosineDeficit (halfSigns fun _ => true) z := by
    simpa [inner_halfSigns, signValue, m] using
      round_error_le_cosineDeficit z (halfSigns fun _ => true)
  refine (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hp) 2).trans ?_
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (ha 0) (ha 1)) (ha 2)) hb)
  refine le_trans (le_of_eq ?_) (fourth_coordinate_bound (z 0 - n 0) (z 1 - n 1)
    (z 2 - n 2) ((∑ i, z i) / 2 - m))
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fin.sum_univ_four, p]
  ring

/-- The global lower bound of Part I, with constant one. -/
theorem infDist_sq_le_unitDeficit (z : X) : infDist z L ^ 2 ≤ unitDeficit z := by
  classical
  let e (i : Fin 4) := signedAxis (i, true)
  let v := halfSigns fun _ => true
  have he {i j : Fin 4} : e i = e j ↔ i = j := by
    refine ⟨fun h => ?_, congrArg e⟩
    by_contra hne
    simpa [e, signedAxis, signValue, hne] using congrArg (fun x : X => x i) h
  have hv (i : Fin 4) : e i ≠ v := by
    intro h
    have := congrArg (fun x : X => x i) h
    norm_num [e, signedAxis, signValue, v, halfSigns] at this
  have hsub : {e 0, e 1, e 2, v} ⊆ finite_unitDirections.toFinset := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    apply finite_unitDirections.mem_toFinset.mpr
    rcases hu with rfl | rfl | rfl | rfl
    · exact signedAxis_mem_U _
    · exact signedAxis_mem_U _
    · exact signedAxis_mem_U _
    · exact halfSigns_mem_U _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun u => cosineDeficit u z) hsub (fun _ _ _ => cosineDeficit_nonneg _ _)
  refine (infDist_sq_le_four_cosineDeficits z).trans ?_
  simpa [he, hv, add_assoc, unitDeficit] using hsum

/-- The checkerboard is exactly the common zero set of the unit deficits. -/
theorem unitDeficit_eq_zero_iff {z : X} : unitDeficit z = 0 ↔ z ∈ L := by
  constructor
  · intro hz
    apply (isClosed_L.mem_iff_infDist_zero ⟨0, zero_mem_L⟩).mpr
    exact sq_eq_zero_iff.mp (le_antisymm ((infDist_sq_le_unitDeficit z).trans_eq hz)
      (sq_nonneg _))
  · intro hz
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨n, hn⟩ := inner_integral hz (finite_unitDirections.mem_toFinset.mp hu).1
    rw [cosineDeficit, real_inner_comm z u, hn, mul_comm, Real.cos_int_mul_two_pi, sub_self]

/-! ## Integrating on the observation ball -/

variable {γ : Measure X} {W : X → ℝ} {D c : ℝ}

/-- With a strictly positive integrable weight, zero phase cost is equivalent
to concentration of the physical measure on the checkerboard. -/
theorem totalPhaseCost_eq_zero_iff (hW : Integrable W γ) (hp : ∀ z, 0 < W z) :
    totalPhaseCost γ W = 0 ↔ ∀ᵐ z ∂γ, z ∈ L := by
  rw [totalPhaseCost_eq_integral hW,
    integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (unitDeficit_nonneg z) (hp z).le)
      (integrable_unitDeficit_mul hW)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, mul_eq_zero, (hp _).ne', or_false,
    unitDeficit_eq_zero_iff]

/-- Only a lower bound on the observation ball is needed. Outside the ball
the weighted deficit contributes a nonnegative remainder. -/
theorem dev_le_totalPhaseCost_of_lower_bound (hγ : TB γ) (hW : Integrable W γ)
    (hn : ∀ z, 0 ≤ W z) (hc : 0 < c) (hl : ∀ z ∈ closedBall (0 : X) D, c ≤ W z) :
    dev D L γ ≤ c⁻¹ * totalPhaseCost γ W := by
  let := hγ.locallyFinite
  have hi := integrable_unitDeficit_mul hW
  have hd := ((continuous_infDist_pt L).pow 2).continuousOn.integrableOn_compact (μ := γ)
    (isCompact_closedBall (0 : X) D)
  rw [le_inv_mul_iff₀ hc, dev, ← integral_const_mul, totalPhaseCost_eq_integral hW]
  refine le_trans ?_ (setIntegral_le_integral (s := closedBall (0 : X) D) hi
    (Filter.Eventually.of_forall fun z => mul_nonneg (unitDeficit_nonneg z) (hn z)))
  refine setIntegral_mono_on (hd.const_mul c) hi.integrableOn measurableSet_closedBall ?_
  intro z hz
  rw [mul_comm c]
  exact mul_le_mul (infDist_sq_le_unitDeficit z) (hl z hz) hc.le (unitDeficit_nonneg z)

/-- For a weight bounded below by a polynomial tail, the localization
constant depends only on the radius, the exponent and the lower bound. -/
theorem dev_le_totalPhaseCost_of_polynomial (hγ : TB γ) (hD : 0 ≤ D)
    (hW : Integrable W γ) (n : ℕ) (hc : 0 < c)
    (hl : ∀ z, c * ((1 + ‖z‖) ^ n)⁻¹ ≤ W z) :
    dev D L γ ≤ (1 + D) ^ n / c * totalPhaseCost γ W := by
  have hn (z : X) : 0 ≤ W z := le_trans (by positivity) (hl z)
  have hb (z : X) (hz : z ∈ closedBall (0 : X) D) : c / (1 + D) ^ n ≤ W z := by
    rw [mem_closedBall, dist_zero_right] at hz
    rw [div_eq_mul_inv]
    exact le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 1 + D) n)) hc.le) (hl z)
  simpa only [inv_div] using
    dev_le_totalPhaseCost_of_lower_bound hγ hW hn (by positivity : 0 < c / (1 + D) ^ n) hb

/-- Physical localization for the reference weight, using translation boundedness alone. -/
theorem TB.dev_le_totalPhaseCost (hγ : TB γ) (hD : 0 ≤ D) :
    dev D L γ ≤ (1 + D) ^ 10 * totalPhaseCost γ phaseWeight := by
  simpa only [div_one] using dev_le_totalPhaseCost_of_polynomial hγ hD
    hγ.integrable_phaseWeight 10 one_pos (by simp [phaseWeight])

/-- Uniform physical localization for an integrable weight with the lower
decay estimate of Part I. -/
theorem physical_localization_of_lower_bound (D : ℝ) (hD : 0 < D) (hc : 0 < c) :
    ∃ G : ℝ, 0 < G ∧ ∀ {γ : Measure X}, TB γ → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) → dev D L γ ≤ G * totalPhaseCost γ W :=
  ⟨(1 + D) ^ 10 / c, by positivity, fun {_} hγ {_} hW hl =>
    dev_le_totalPhaseCost_of_polynomial hγ hD.le hW 10 hc hl⟩

/-- The physical localization estimate with a single constant for all
translation-bounded measures at a fixed radius. -/
theorem physical_localization (D : ℝ) (hD : 0 < D) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ γ : Measure X, TB γ →
      dev D L γ ≤ G * totalPhaseCost γ phaseWeight :=
  ⟨(1 + D) ^ 10, by positivity, fun _ hγ => hγ.dev_le_totalPhaseCost hD.le⟩

end Cell
