-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic

@[expose] public section

namespace Cell

/-!
# Uniform absorption for the overlap estimate

The main theorem is `Cell.stability_of_absorption`. Its analytic inputs are
`Absorption.Uniform` and `Absorption.Localization`. In the former, `Smoothing`
contains the pointwise estimates on the regularized overlap, `Bounds`
contains the integral identities and moment estimates for one pair, and
`Recovered` is the lower bound (7).

The scale is chosen using only the constants in the local moment estimates
and the coefficient of the second moment in (8). The recovery constant at
that scale is allowed to be arbitrarily large.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Absorption

/-! ## The two absorptions -/

/-- Coefficient of both terms on the right of (15). -/
def momentConstant (a b c : ℝ) : ℝ := a * (3 + 2 * b) / c

/-- Insert (14) in the comparison with the lattice sum. For small enough
`ε`, the term `a * ε^3 * P` is bounded by the loss `c * P`. -/
theorem absorb_normal {a b c ε e t l P S : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hsmall : a * ε ≤ c)
    (he : 0 ≤ e) (ht : 0 ≤ t) (hP : 0 ≤ P)
    (hl : |l| ≤ b * e + P + b * (e + t) / ε)
    (hcomp : c * (P + S) ≤ a * e + a * ε * (e + t) + a * ε^3 * (|l| + t)) :
    S ≤ momentConstant a b c * (e + ε * t) := by
  have h₂ : ε^2 ≤ ε := by nlinarith
  have h₃ : ε^3 ≤ ε := by
    calc
      ε^3 = ε^2 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (h₂.trans hε₁) hε.le
      _ = ε := one_mul ε
  have h₁ : ε * (e + t) ≤ e + ε * t := by
    linarith only [mul_le_mul_of_nonneg_right hε₁ he]
  have hdiv : ε^3 * (b * (e + t) / ε) = b * (ε^2 * (e + t)) := by
    field_simp
  have htail : ε^3 * (|l| + t) ≤ ε^3 * P + (2 * b + 1) * (e + ε * t) := by
    have hle := mul_le_mul_of_nonneg_left hl (pow_nonneg hε.le 3)
    rw [mul_add, hdiv] at hle
    have he' : ε^3 * e ≤ e + ε * t := by
      linarith only [mul_le_mul_of_nonneg_right (h₃.trans hε₁) he, mul_nonneg hε.le ht]
    have ht' : ε^2 * (e + t) ≤ e + ε * t :=
      (mul_le_mul_of_nonneg_right h₂ (add_nonneg he ht)).trans h₁
    linarith only [hle, mul_le_mul_of_nonneg_left he' hb,
      mul_le_mul_of_nonneg_left ht' hb, mul_le_mul_of_nonneg_right h₃ ht, he]
  have hp : a * ε^3 * P ≤ c * P :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₃ ha).trans hsmall) hP
  rw [momentConstant, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hcomp, hp, mul_le_mul_of_nonneg_left htail ha,
    mul_le_mul_of_nonneg_left h₁ ha, mul_nonneg ha (mul_nonneg hε.le ht)]

/-- Fix a single scale before invoking recovery at any radius. -/
theorem exists_scale {a b c k ε₀ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hk : 0 < k) (h₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ε ≤ 1 ∧ a * ε ≤ c ∧
      k * momentConstant a b c * ε ≤ 1 / 2 := by
  have hM : 0 < momentConstant a b c := by unfold momentConstant; positivity
  obtain ⟨ε, hε, h⟩ := exists_between
    (show 0 < min ε₀ (min 1 (min (c / a) ((1 / 2) / (k * momentConstant a b c)))) by
      positivity)
  simp only [lt_min_iff] at h
  obtain ⟨hε₀, hε₁, hεa, hεk⟩ := h
  refine ⟨ε, hε, hε₀, hε₁.le, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp hεa.le
  · rw [mul_comm]
    exact (le_div_iff₀ (mul_pos hk hM)).mp hεk.le

/-- Young's inequality, including the case of zero excess. -/
theorem absorb_sqrt {B e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (h : t ≤ B * (e + Real.sqrt (e * t))) :
    t ≤ (2 * B + B^2) * e := by
  rw [Real.sqrt_mul he] at h
  have hs := sq_nonneg (Real.sqrt t - B * Real.sqrt e)
  rw [sub_sq, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt he] at hs
  linarith only [h, hs]

/-- The coefficient of the second moment is independent of the radius.
Only the first coefficient in (8) depends on the chosen radius. -/
theorem absorb_second {R k M ε e t S : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hsmall : k * M * ε ≤ 1 / 2) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hS : S ≤ M * (e + ε * t))
    (hrec : t ≤ R * (e + Real.sqrt (e * t)) + k * S) :
    t ≤ (2 * (2 * (R + k * M)) + (2 * (R + k * M))^2) * e := by
  apply absorb_sqrt he ht
  linarith only [hrec, mul_le_mul_of_nonneg_left hS hk,
    mul_le_mul_of_nonneg_right hsmall ht,
    mul_nonneg (mul_nonneg hk hM) (Real.sqrt_nonneg (e * t))]

/-! ## Localized moments

The measure used for local estimates can be the symmetry average of the
reciprocal measure. All errors are charged to the original excess.
-/

/-- Common test functions and constants. Here `Φ` is the test in (4),
`H ε` is the regularized overlap in (9), and the cutoff `χ` is one on
the ball of radius 1/200 and supported in the ball of radius 1/100.
We use a common upper constant `A` and a common lower constant `c`. -/
structure Tests where
  units : Finset X
  vertices : Finset X
  unit_iff : ∀ u, u ∈ units ↔ u ∈ U
  units_nonempty : units.Nonempty
  vertex_norm : ∀ p ∈ vertices, ‖p‖ ≤ 2
  χ : X → ℝ
  χ_measurable : Measurable χ
  χ_one : ∀ x, ‖x‖ ≤ 1 / 200 → χ x = 1
  χ_zero : ∀ x, 1 / 100 < ‖x‖ → χ x = 0
  Φ : X → ℝ
  H : ℝ → X → ℝ
  A : ℝ
  c : ℝ
  c₀ : ℝ
  ε₀ : ℝ
  one_le_A : 1 ≤ A
  c_pos : 0 < c
  c_le : c ≤ 1
  c₀_pos : 0 < c₀
  c₀_le : c₀ ≤ 1
  ε₀_pos : 0 < ε₀
  ε₀_le : ε₀ ≤ 1 / 200

theorem Tests.A_pos (d : Tests) : 0 < d.A := lt_of_lt_of_le zero_lt_one d.one_le_A

/-- Data for one pair. The reciprocal measure `σ` may be symmetrized,
`T` is the phase deficit, and `l` denotes the scalar λ in (6). -/
structure Sample where
  σ : Measure X
  /-- The remaining measure on the common compact support, off the lattice. -/
  rest : Measure X
  T : ℝ
  l : ℝ

def cut (d : Tests) (z : Sample) (p : X) : Measure X :=
  z.σ.withDensity fun x => ENNReal.ofReal (d.χ (x - p))

theorem cut_support (d : Tests) (z : Sample) (p : X) :
    ∀ᵐ x ∂cut d z p, ‖x - p‖ ≤ 1 / 100 := by
  unfold cut
  have hχ : Measurable (fun x : X => d.χ (x - p)) :=
    d.χ_measurable.comp (measurable_id.sub measurable_const)
  rw [ae_withDensity_iff hχ.ennreal_ofReal]
  filter_upwards with x hx
  by_contra! h
  exact hx (by simp [d.χ_zero _ h])

def Q (p : X) (μ : Measure X) : ℝ := ∫ x, ‖x - p‖^2 ∂μ

def w (p : X) (μ : Measure X) : X := ∫ x, x - p ∂μ

def normal (u x : X) : ℝ := ⟪u, x - u⟫

def truncated (ε : ℝ) (u x : X) : ℝ := min (max (normal u x) 0) ε

def P (d : Tests) (z : Sample) (ε : ℝ) : ℝ :=
  ∑ u ∈ d.units, ∫ x, truncated ε u x ∂cut d z u

def S (d : Tests) (z : Sample) (r : ℝ) : ℝ :=
  ∑ u ∈ d.units, ∫ x in closedBall u r, ‖x - u‖^2 ∂z.σ

/-- Localized form of (6) and the overlap budget on one cutoff. -/
structure Moments (d : Tests) (z : Sample) (e : ℝ) (p : X) : Prop where
  finite : IsFiniteMeasure (cut d z p)
  overlap_int : Integrable h (cut d z p)
  overlap : (∫ x, h x ∂cut d z p) ≤ e
  mass_sq : |(cut d z p).real Set.univ - 1| + Q p (cut d z p) ≤ d.A * (e + z.T)

variable {d : Tests} {z : Sample} {p u : X} {e ε r : ℝ}

theorem overlap_nonneg (x : X) : 0 ≤ h x := by
  unfold h rho
  positivity

theorem excess_nonneg (ν : Measure X) : 0 ≤ E ν :=
  integral_nonneg overlap_nonneg

theorem Moments.displacement_int (m : Moments d z e p) :
    Integrable (fun x => x - p) (cut d z p) := by
  let := m.finite
  exact (integrable_const (1 / 100 : ℝ)).mono'
    (by fun_prop) (cut_support d z p)

theorem Moments.sq_int (m : Moments d z e p) :
    Integrable (fun x => ‖x - p‖^2) (cut d z p) := by
  let := m.finite
  refine (integrable_const ((1 / 100 : ℝ)^2)).mono' (by fun_prop) ?_
  filter_upwards [cut_support d z p] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem normal_le (hu : u ∈ U) (x : X) : |normal u x| ≤ ‖x - u‖ := by
  simpa [normal, hu.2] using abs_real_inner_le_norm u (x - u)

theorem Moments.truncated_int (m : Moments d z e u) (hε : 0 < ε) :
    Integrable (truncated ε u) (cut d z u) := by
  let := m.finite
  refine (integrable_const ε).mono' (by unfold truncated normal; fun_prop) ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [truncated, Real.norm_of_nonneg (le_min (le_max_right _ _) hε.le)]
    exact min_le_right _ _

theorem P_nonneg (d : Tests) (z : Sample) (hε : 0 < ε) : 0 ≤ P d z ε :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => le_min (le_max_right _ _) hε.le

theorem Moments.mass_error (m : Moments d z e p) {v : ℝ}
    (hv : |v| ≤ d.A * ε) :
    v * ((cut d z p).real Set.univ - 1) ≤ d.A^2 * ε * (e + z.T) := by
  have hq : 0 ≤ Q p (cut d z p) := integral_nonneg fun _ => sq_nonneg _
  have hm := (le_add_of_nonneg_right hq).trans m.mass_sq
  calc
    _ ≤ |v * ((cut d z p).real Set.univ - 1)| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ d.A * ε * (d.A * (e + z.T)) :=
      mul_le_mul hv hm (abs_nonneg _) ((abs_nonneg _).trans hv)
    _ = _ := by ring

theorem Moments.inner_int (m : Moments d z e p) (v : X) :
    Integrable (fun x => ⟪v, x - p⟫) (cut d z p) := by
  refine (m.displacement_int.norm.const_mul ‖v‖).mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _

/-- Split the normal displacement into the inward side, its truncated
outward part, and a quadratic tail. -/
theorem normal_split (hu : u ∈ U) (hε : 0 < ε) (x : X) :
    |normal u x| ≤ max (-normal u x) 0 + truncated ε u x + ‖x - u‖^2 / ε := by
  have hq : 0 ≤ ‖x - u‖^2 / ε := by positivity
  unfold truncated
  by_cases h : normal u x ≤ 0
  · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h), max_eq_right h, min_eq_left hε.le]
    linarith
  rw [abs_of_pos (lt_of_not_ge h), max_eq_left (le_of_not_ge h)]
  rcases le_total (normal u x) ε with hle | hle
  · rw [min_eq_left hle]
    linarith [le_max_right (-normal u x) 0]
  have hn := (le_abs_self _).trans (normal_le hu x)
  have ht : normal u x ≤ ‖x - u‖^2 / ε := by
    rw [le_div_iff₀ hε, sq]
    exact mul_le_mul hn (hle.trans hn) hε.le (norm_nonneg _)
  linarith [le_max_right (-normal u x) 0, le_min (hε.le.trans hle) hε.le]

/-- Equation (14), with coefficient one on the truncated moment. -/
theorem first_moment (hu : u ∈ d.units) (m : Moments d z e u)
    (hw : w u (cut d z u) = z.l • u)
    (hin : ∀ x, ‖x - u‖ ≤ 1 / 100 → max (-normal u x) 0 ≤ d.A * h x)
    (hε : 0 < ε) :
    |z.l| ≤ d.A * e + P d z ε + d.A * (e + z.T) / ε := by
  have hu' := (d.unit_iff u).mp hu
  have hi : (∫ x, normal u x ∂cut d z u) = z.l := by
    unfold normal
    rw [integral_inner m.displacement_int]
    change ⟪u, w u (cut d z u)⟫ = z.l
    rw [hw, real_inner_smul_right, real_inner_self_eq_norm_sq, hu'.2]
    ring
  have ha := m.overlap_int.const_mul d.A
  have hp := m.truncated_int hε
  have hq := m.sq_int.div_const ε
  have hI : Integrable (normal u) (cut d z u) := m.inner_int u
  have hP : (∫ x, truncated ε u x ∂cut d z u) ≤ P d z ε :=
    Finset.single_le_sum (f := fun v => ∫ x, truncated ε v x ∂cut d z v)
      (fun _ _ => integral_nonneg fun _ => le_min (le_max_right _ _) hε.le) hu
  have hQ := (le_add_of_nonneg_left (abs_nonneg _)).trans m.mass_sq
  calc
    |z.l| = |∫ x, normal u x ∂cut d z u| := by rw [hi]
    _ ≤ ∫ x, |normal u x| ∂cut d z u := abs_integral_le_integral_abs
    _ ≤ ∫ x, d.A * h x + truncated ε u x + ‖x - u‖^2 / ε ∂cut d z u := by
      refine integral_mono_ae hI.abs ((ha.add hp).add hq) ?_
      filter_upwards [cut_support d z u] with x hx
      exact (normal_split hu' hε x).trans
        (add_le_add (add_le_add (hin x hx) le_rfl) le_rfl)
    _ ≤ _ := by
      have hap : Integrable (fun x => d.A * h x + truncated ε u x) (cut d z u) := ha.add hp
      rw [integral_add hap hq, integral_add ha hp, integral_const_mul, integral_div]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left m.overlap d.A_pos.le) hP)
        (div_le_div_of_nonneg_right hQ hε.le)

/-! ## From recovery of mass to the bound for the phase deficit -/

/-- Equation (4) and the estimates on its test function. -/
structure Phase (d : Tests) (z : Sample) (e : ℝ) : Prop where
  nonneg : 0 ≤ z.T
  identity : z.T = rho * ∑ u ∈ d.units,
    ((∫ x, d.Φ x ∂z.σ) - ∫ x, d.Φ (x - u) ∂z.σ)
  at_zero : (∫ x, d.Φ x ∂z.σ) ≤ 1 + d.A * e
  translate_int : ∀ u ∈ d.units, Integrable (fun x => d.Φ (x - u)) z.σ
  positive : ∀ x, 0 ≤ d.Φ x
  quadratic : ∀ x, 1 - d.Φ x ≤ d.A * ‖x‖^2

/-- The cutoff does not affect integrals on the smaller ball. -/
theorem cut_restrict (d : Tests) (z : Sample) (u : X) (hr : r ≤ 1 / 200) :
    (cut d z u).restrict (closedBall u r) = z.σ.restrict (closedBall u r) := by
  unfold cut
  rw [restrict_withDensity measurableSet_closedBall]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  simp [d.χ_one _ (hx.trans hr)]

/-- The mass recovered at a unit, in the form (7). -/
def Recovered (z : Sample) (e R r : ℝ) (u : X) : Prop :=
  1 - R * (e + Real.sqrt (e * z.T)) ≤ z.σ.real (closedBall u r)

/-- Scalar part of the two-facet argument for (7). The 24 patches are
indexed by the sign triple and the distinguished coordinate. The cover
need not be disjoint. The constant `R` can depend on the radius. -/
theorem recovered_of_comparisons {R G : ℝ} (hR : 0 ≤ R)
    (region : Set X) (patch : Fin 24 → Set X) (left right : Fin 24 → ℝ)
    (center : 1 - R * Real.sqrt (e * z.T) ≤ G)
    (region_mass : G ≤ z.σ.real region + R * e)
    (cover : z.σ.real region ≤ z.σ.real (closedBall u r) + ∑ i, z.σ.real (patch i))
    (lower : ∀ i, 1 - R * (e + Real.sqrt (e * z.T)) ≤ left i)
    (upper : ∀ i, right i ≤ 1 + R * (e + Real.sqrt (e * z.T)))
    (gain : ∀ i, z.σ.real (patch i) ≤ right i - left i + R * e) :
    Recovered z e (73 * R) r u := by
  have hsum : (∑ i, z.σ.real (patch i)) ≤
      ∑ _i : Fin 24, 3 * R * (e + Real.sqrt (e * z.T)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [gain i, lower i, upper i, mul_nonneg hR (Real.sqrt_nonneg (e * z.T))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  unfold Recovered
  linarith only [center, region_mass, cover, hsum]

theorem Phase.translate_lower (ph : Phase d z e) (hu : u ∈ d.units)
    (m : Moments d z e u) (hr : r ≤ 1 / 200) :
    z.σ.real (closedBall u r) - d.A * (∫ x in closedBall u r, ‖x - u‖^2 ∂z.σ) ≤
      ∫ x, d.Φ (x - u) ∂z.σ := by
  let := m.finite
  have hfin : IsFiniteMeasure (z.σ.restrict (closedBall u r)) := by
    rw [← cut_restrict d z u hr]
    infer_instance
  have hq : Integrable (fun x => ‖x - u‖^2) (z.σ.restrict (closedBall u r)) := by
    rw [← cut_restrict d z u hr]
    exact m.sq_int.integrableOn
  have hi := ph.translate_int u hu
  calc
    _ = ∫ x in closedBall u r, 1 - d.A * ‖x - u‖^2 ∂z.σ := by
      rw [integral_sub (integrable_const 1) (hq.const_mul d.A),
        setIntegral_const, smul_eq_mul, mul_one, integral_const_mul]
    _ ≤ ∫ x in closedBall u r, d.Φ (x - u) ∂z.σ := by
      refine integral_mono ((integrable_const 1).sub (hq.const_mul d.A)) hi.integrableOn ?_
      intro x
      change 1 - d.A * ‖x - u‖^2 ≤ d.Φ (x - u)
      linarith only [ph.quadratic (x - u)]
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => ph.positive _)

def recoveryConstant (d : Tests) (R : ℝ) : ℝ := rho * d.units.card * (d.A + R)

/-- Equation (8). The radius-dependent constant is isolated in the first term. -/
theorem phase_bound {R : ℝ} (ph : Phase d z e)
    (hm : ∀ u ∈ d.units, Moments d z e u)
    (hradius : r ≤ 1 / 200)
    (hrec : ∀ u ∈ d.units, Recovered z e R r u) :
    z.T ≤ recoveryConstant d R * (e + Real.sqrt (e * z.T)) + rho * d.A * S d z r := by
  let F := e + Real.sqrt (e * z.T)
  calc
    z.T = _ := ph.identity
    _ ≤ rho * ∑ u ∈ d.units,
        ((d.A + R) * F + d.A * ∫ x in closedBall u r, ‖x - u‖^2 ∂z.σ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by unfold rho; norm_num)
      intro u hu
      have hr := hrec u hu
      unfold Recovered at hr
      unfold F
      linarith only [ph.translate_lower hu (hm u hu) hradius, ph.at_zero, hr,
        mul_nonneg d.A_pos.le (Real.sqrt_nonneg (e * z.T))]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      unfold recoveryConstant S F
      ring

/-! ## Facet curvature -/

/-- Axial and tangential estimates (11), together with coordinate
monotonicity and the cost of moving inward. In the tangent plane the
squared length is the full squared length minus the normal square. -/
structure Facet (d : Tests) (ε : ℝ) (u : X) : Prop where
  value : |d.H ε u| ≤ d.A * ε
  inward : ∀ x, ‖x - u‖ ≤ 1 / 100 → max (-normal u x) 0 ≤ d.A * h x
  axial : ∀ a : ℝ, 0 ≤ a →
    4 * d.c * min a ε ≤ d.H ε u - d.H ε (u + a • u)
  transverse : ∀ x, ‖x - u‖ ≤ d.c₀ * ε →
    2 * d.c * (‖x - u‖^2 - normal u x ^ 2) ≤ d.H ε u - d.H ε (x - normal u x • u)
  compare_axial : ∀ x, ‖x - u‖ ≤ 1 / 100 →
    d.H ε x ≤ d.H ε (u + max (normal u x) 0 • u) + d.A * h x
  compare_transverse : ∀ x, ‖x - u‖ ≤ 1 / 100 →
    d.H ε x ≤ d.H ε (x - normal u x • u) + d.A * h x

def ballMoment (u : X) (r : ℝ) : X → ℝ :=
  (closedBall u r).indicator (fun x => ‖x - u‖^2)

/-- On the smaller ball the normal square is already paid for by
the inward budget and the truncated outward displacement. -/
theorem Facet.normal_sq (f : Facet d ε u) (hu : u ∈ U)
    {x : X} (hx : ‖x - u‖ ≤ 1 / 100) (hxε : ‖x - u‖ ≤ ε) :
    normal u x ^ 2 ≤ d.A * h x + truncated ε u x := by
  have hn := normal_le hu x
  have habs : normal u x ^ 2 ≤ |normal u x| := by
    have hone : |normal u x| ≤ 1 := by linarith only [hn, hx]
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hone
  have hmax : max (normal u x) 0 ≤ ε :=
    max_le ((le_abs_self _).trans (hn.trans hxε)) ((norm_nonneg _).trans hxε)
  rw [truncated, min_eq_left hmax]
  apply habs.trans
  rcases le_total 0 (normal u x) with hpos | hneg
  · rw [abs_of_nonneg hpos, max_eq_left hpos]
    exact le_add_of_nonneg_left (mul_nonneg d.A_pos.le (overlap_nonneg _))
  · rw [abs_of_nonpos hneg, max_eq_right hneg, add_zero]
    exact (le_max_left _ _).trans (f.inward x hx)

/-- The combined pointwise estimate (10). -/
theorem Facet.pointwise (f : Facet d ε u) (hu : u ∈ U) (hε : 0 < ε)
    {x : X} (hx : ‖x - u‖ ≤ 1 / 100) :
    d.H ε x - d.H ε u + d.c * (truncated ε u x + ballMoment u (d.c₀ * ε) x) ≤
      2 * d.A * h x := by
  have ha : d.H ε x - d.H ε u + 4 * d.c * truncated ε u x ≤ d.A * h x := by
    unfold truncated
    linarith only [f.axial (max (normal u x) 0) (le_max_right _ _), f.compare_axial x hx]
  have he := mul_nonneg d.A_pos.le (overlap_nonneg x)
  unfold ballMoment
  by_cases hx' : x ∈ closedBall u (d.c₀ * ε)
  · rw [Set.indicator_of_mem hx']
    rw [mem_closedBall, dist_eq_norm] at hx'
    have hr : d.c₀ * ε ≤ ε := mul_le_of_le_one_left hε.le d.c₀_le
    have hs := mul_le_mul_of_nonneg_left (f.normal_sq hu hx (hx'.trans hr)) d.c_pos.le
    linarith only [ha, hs, f.transverse x hx', f.compare_transverse x hx,
      mul_le_of_le_one_left he d.c_le]
  · rw [Set.indicator_of_notMem hx']
    have ht : 0 ≤ truncated ε u x := le_min (le_max_right _ _) hε.le
    linarith only [ha, he, mul_nonneg d.c_pos.le ht]

/-- Integrate (10), keeping the coefficient of the two favorable terms. -/
theorem Facet.integral_bound (f : Facet d ε u) (hu : u ∈ U) (hε : 0 < ε)
    (m : Moments d z e u) (hi : Integrable (d.H ε) (cut d z u))
    (hr : d.c₀ * ε ≤ 1 / 200) :
    (∫ x, d.H ε x ∂cut d z u) - d.H ε u +
      d.c * ((∫ x, truncated ε u x ∂cut d z u) +
        ∫ x in closedBall u (d.c₀ * ε), ‖x - u‖^2 ∂z.σ) ≤
      2 * d.A * e + d.A^2 * ε * (e + z.T) := by
  let := m.finite
  have hb : Integrable (ballMoment u (d.c₀ * ε)) (cut d z u) :=
    m.sq_int.indicator measurableSet_closedBall
  have hp := m.truncated_int hε
  have hs : Integrable (fun x => truncated ε u x + ballMoment u (d.c₀ * ε) x)
      (cut d z u) := hp.add hb
  have hd : Integrable (fun x => d.H ε x - d.H ε u) (cut d z u) :=
    hi.sub (integrable_const _)
  have hle : (∫ x, d.H ε x - d.H ε u +
      d.c * (truncated ε u x + ballMoment u (d.c₀ * ε) x) ∂cut d z u) ≤
      ∫ x, 2 * d.A * h x ∂cut d z u := by
    refine integral_mono_ae (hd.add (hs.const_mul _)) (m.overlap_int.const_mul _) ?_
    filter_upwards [cut_support d z u] with x hx
    exact f.pointwise hu hε hx
  rw [integral_add hd (hs.const_mul _), integral_sub hi (integrable_const _),
    integral_const, smul_eq_mul, integral_const_mul, integral_add hp hb, integral_const_mul,
    ballMoment, integral_indicator measurableSet_closedBall, cut_restrict d z u hr] at hle
  linarith only [hle, m.mass_error f.value,
    mul_le_mul_of_nonneg_left m.overlap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.A_pos.le)]

/-! ## Vertices -/

/-- Taylor control within the smoothing radius and the local Lipschitz
estimate outside it. Here `g` is the gradient at the vertex. -/
structure Vertex (d : Tests) (ε : ℝ) (p g : X) : Prop where
  nonneg : 0 ≤ d.H ε p
  value : d.H ε p ≤ d.A * ε^4
  gradient : ‖g‖ ≤ d.A * ε^3
  near : ∀ x, ‖x - p‖ ≤ ε →
    d.H ε x ≤ d.H ε p + ⟪g, x - p⟫ + d.A * ε * ‖x - p‖^2
  far : ∀ x, ε ≤ ‖x - p‖ → ‖x - p‖ ≤ 1 / 100 →
    d.H ε x ≤ h x + d.A * ε * ‖x - p‖^3

variable {g : X}

/-- The two ranges of (13). -/
theorem Vertex.pointwise (v : Vertex d ε p g) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {x : X} (hx : ‖x - p‖ ≤ 1 / 100) :
    d.H ε x ≤ d.H ε p + ⟪g, x - p⟫ + h x + 2 * d.A * ε * ‖x - p‖^2 := by
  have ha := mul_nonneg d.A_pos.le hε.le
  rcases le_total ‖x - p‖ ε with hle | hle
  · linarith only [v.near x hle, overlap_nonneg x, mul_nonneg ha (sq_nonneg ‖x - p‖)]
  have h₃ : ‖x - p‖^3 ≤ ‖x - p‖^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hx])
  have h₂ : ε^2 ≤ ‖x - p‖ := (pow_le_of_le_one hε.le hε₁ (by decide : 2 ≠ 0)).trans hle
  have hlin : -⟪g, x - p⟫ ≤ d.A * ε * ‖x - p‖^2 := by
    calc
      _ ≤ ‖g‖ * ‖x - p‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ d.A * ε^3 * ‖x - p‖ := mul_le_mul_of_nonneg_right v.gradient (norm_nonneg _)
      _ = d.A * ε * (ε^2 * ‖x - p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [sq ‖x - p‖]; exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) ha
  linarith only [v.far x hle hx, v.nonneg, hlin, mul_le_mul_of_nonneg_left h₃ ha]

theorem Vertex.linear_bound (v : Vertex d ε p g) (hp : p ∈ d.vertices)
    (hε : 0 < ε) (ht : 0 ≤ z.T)
    (hw : ‖w p (cut d z p) - z.l • p‖ ≤ d.A * z.T) :
    ⟪g, w p (cut d z p)⟫ ≤ 2 * d.A^2 * ε^3 * (|z.l| + z.T) := by
  have hw' := (norm_sub_norm_le (w p (cut d z p)) (z.l • p)).trans hw
  rw [norm_smul, Real.norm_eq_abs] at hw'
  have hb : ‖w p (cut d z p)‖ ≤ 2 * d.A * (|z.l| + z.T) := by
    linarith only [hw', mul_le_mul_of_nonneg_left (d.vertex_norm p hp) (abs_nonneg z.l),
      mul_le_mul_of_nonneg_right d.one_le_A (abs_nonneg z.l), mul_nonneg d.A_pos.le ht]
  calc
    _ ≤ ‖g‖ * ‖w p (cut d z p)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ d.A * ε^3 * (2 * d.A * (|z.l| + z.T)) :=
      mul_le_mul v.gradient hb (norm_nonneg _) (mul_nonneg d.A_pos.le (pow_nonneg hε.le _))
    _ = _ := by ring

/-- Use the first moment before estimating the gradient term. This avoids
a square-root error at the vertices. -/
theorem Vertex.integral_bound (v : Vertex d ε p g) (hp : p ∈ d.vertices)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ht : 0 ≤ z.T)
    (m : Moments d z e p) (hi : Integrable (d.H ε) (cut d z p))
    (hw : ‖w p (cut d z p) - z.l • p‖ ≤ d.A * z.T) :
    (∫ x, d.H ε x ∂cut d z p) - d.H ε p ≤
      e + 3 * d.A^2 * ε * (e + z.T) + 2 * d.A^2 * ε^3 * (|z.l| + z.T) := by
  let := m.finite
  have hval : |d.H ε p| ≤ d.A * ε := by
    rw [abs_of_nonneg v.nonneg]
    exact v.value.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hε.le hε₁ (by decide : 4 ≠ 0)) d.A_pos.le)
  have hl : Integrable (fun x => d.H ε p + ⟪g, x - p⟫) (cut d z p) :=
    (integrable_const _).add (m.inner_int _)
  have hlh : Integrable (fun x => d.H ε p + ⟪g, x - p⟫ + h x) (cut d z p) :=
    hl.add m.overlap_int
  have hle : (∫ x, d.H ε x ∂cut d z p) ≤
      ∫ x, d.H ε p + ⟪g, x - p⟫ + h x + 2 * d.A * ε * ‖x - p‖^2 ∂cut d z p := by
    refine integral_mono_ae hi (hlh.add (m.sq_int.const_mul _)) ?_
    filter_upwards [cut_support d z p] with x hx
    exact v.pointwise hε hε₁ hx
  rw [integral_add hlh (m.sq_int.const_mul _), integral_add hl m.overlap_int,
    integral_add (integrable_const _) (m.inner_int _), integral_const, smul_eq_mul,
    integral_inner m.displacement_int, integral_const_mul] at hle
  have hq := (le_add_of_nonneg_left (abs_nonneg _)).trans m.mass_sq
  have hlin := v.linear_bound hp hε ht hw
  unfold w at hlin
  unfold Q at hq
  linarith only [hle, hlin, m.mass_error hval, m.overlap,
    mul_le_mul_of_nonneg_left hq (mul_nonneg d.A_pos.le hε.le)]

/-! ## Comparison with the lattice sum -/

/-- Uniform analytic estimates for the smoothing. The lattice identity is
the tiling side of (9). -/
structure Smoothing (d : Tests) (ε : ℝ) : Prop where
  tile : d.H ε 0 + (∑ u ∈ d.units, d.H ε u) + (∑ p ∈ d.vertices, d.H ε p) = 1
  at_zero : d.H ε 0 ∈ Set.Icc (0 : ℝ) 1
  maximum : ∀ x, d.H ε x ≤ d.H ε 0
  lipschitz_error : ∀ x, d.H ε x ≤ h x + d.A * ε
  facet : ∀ u ∈ d.units, Facet d ε u
  vertex : ∀ p ∈ d.vertices, ∃ g, Vertex d ε p g

/-- The Fourier side of (9) and an upper bound by localized integrals. -/
structure Comparison (d : Tests) (z : Sample) (ε : ℝ) : Prop where
  lower : 1 ≤ ∫ x, d.H ε x ∂z.σ
  partition : (∫ x, d.H ε x ∂z.σ) ≤
    (∫ x, d.H ε x ∂cut d z 0) +
    (∑ u ∈ d.units, ∫ x, d.H ε x ∂cut d z u) +
    (∑ p ∈ d.vertices, ∫ x, d.H ε x ∂cut d z p) +
    (∫ x, d.H ε x ∂z.rest)
  zero_int : Integrable (d.H ε) (cut d z 0)
  unit_int : ∀ u ∈ d.units, Integrable (d.H ε) (cut d z u)
  vertex_int : ∀ p ∈ d.vertices, Integrable (d.H ε) (cut d z p)
  rest_int : Integrable (d.H ε) z.rest

/-- Estimates for one pair before selecting the scale. All constants here
are common to all pairs. Only finitely many instances of (6) are used. -/
structure Bounds (d : Tests) (z : Sample) (e : ℝ) : Prop where
  phase : Phase d z e
  units : ∀ u ∈ d.units, Moments d z e u
  vertices : ∀ p ∈ d.vertices, Moments d z e p
  unit_first : ∀ u ∈ d.units, w u (cut d z u) = z.l • u
  vertex_first : ∀ p ∈ d.vertices, ‖w p (cut d z p) - z.l • p‖ ≤ d.A * z.T
  zero_finite : IsFiniteMeasure (cut d z 0)
  zero_mass : (cut d z 0).real Set.univ ≤ 1 + d.A * e
  rest_finite : IsFiniteMeasure z.rest
  rest_mass : z.rest.real Set.univ ≤ d.A * (e + z.T)
  rest_overlap_int : Integrable h z.rest
  rest_overlap : (∫ x, h x ∂z.rest) ≤ e
  comparison : ∀ ε : ℝ, 0 < ε → ε < d.ε₀ → Comparison d z ε

theorem Bounds.zero_bound (b : Bounds d z e) (he : 0 ≤ e)
    (s : Smoothing d ε) (q : Comparison d z ε) :
    (∫ x, d.H ε x ∂cut d z 0) - d.H ε 0 ≤ d.A * e := by
  let := b.zero_finite
  have hle := integral_mono q.zero_int (integrable_const (d.H ε 0)) s.maximum
  rw [integral_const, smul_eq_mul] at hle
  linarith only [hle, mul_le_mul_of_nonneg_right b.zero_mass s.at_zero.1,
    mul_le_of_le_one_right (mul_nonneg d.A_pos.le he) s.at_zero.2]

theorem Bounds.rest_bound (b : Bounds d z e) (hε : 0 < ε)
    (s : Smoothing d ε) (q : Comparison d z ε) :
    (∫ x, d.H ε x ∂z.rest) ≤ e + d.A^2 * ε * (e + z.T) := by
  let := b.rest_finite
  have hle : (∫ x, d.H ε x ∂z.rest) ≤ ∫ x, h x + d.A * ε ∂z.rest :=
    integral_mono q.rest_int (b.rest_overlap_int.add (integrable_const _)) s.lipschitz_error
  rw [integral_add b.rest_overlap_int (integrable_const _), integral_const, smul_eq_mul] at hle
  linarith only [hle, b.rest_overlap,
    mul_le_mul_of_nonneg_right b.rest_mass (mul_nonneg d.A_pos.le hε.le)]

/-- A common upper bound per cutoff, with the losses at the units
moved to the left. -/
def allowance (d : Tests) (z : Sample) (e ε : ℝ) : ℝ :=
  3 * d.A^2 * (e + ε * (e + z.T) + ε^3 * (|z.l| + z.T))

theorem allowance_bounds (d : Tests) (he : 0 ≤ e) (ht : 0 ≤ z.T) (hε : 0 < ε) :
    d.A * e ≤ allowance d z e ε ∧
    e + d.A^2 * ε * (e + z.T) ≤ allowance d z e ε ∧
    2 * d.A * e + d.A^2 * ε * (e + z.T) ≤ allowance d z e ε ∧
    e + 3 * d.A^2 * ε * (e + z.T) + 2 * d.A^2 * ε^3 * (|z.l| + z.T) ≤
      allowance d z e ε := by
  have h₁ := mul_le_mul_of_nonneg_right d.one_le_A he
  have h₂ := mul_le_mul_of_nonneg_right
    (show d.A ≤ d.A^2 by nlinarith [d.one_le_A]) he
  have hp := mul_nonneg (mul_nonneg (sq_nonneg d.A) hε.le) (add_nonneg he ht)
  have hq := mul_nonneg (mul_nonneg (sq_nonneg d.A) (pow_nonneg hε.le 3))
    (add_nonneg (abs_nonneg z.l) ht)
  unfold allowance
  exact ⟨by linarith only [h₁, h₂, hp, hq, he], by linarith only [h₁, h₂, hp, hq, he],
    by linarith only [h₁, h₂, hp, hq, he], by linarith only [h₁, h₂, hq, he]⟩

def comparisonConstant (d : Tests) : ℝ :=
  (2 + (d.units.card : ℝ) + d.vertices.card) * (3 * d.A^2)

theorem comparisonConstant_pos (d : Tests) : 0 < comparisonConstant d := by
  have := d.A_pos
  unfold comparisonConstant
  positivity

theorem radius_lt (hε : 0 < ε) (h₀ : ε < d.ε₀) : d.c₀ * ε < 1 / 200 :=
  (mul_le_of_le_one_left hε.le d.c₀_le).trans_lt (h₀.trans_le d.ε₀_le)

/-- Sum the four contributions of the cover, subtracting their lattice
contributions. No estimate of the first moment is used here. -/
theorem comparison_bound (b : Bounds d z e) (he : 0 ≤ e)
    (hε : 0 < ε) (h₀ : ε < d.ε₀) (s : Smoothing d ε) :
    d.c * (P d z ε + S d z (d.c₀ * ε)) ≤
      comparisonConstant d * e + comparisonConstant d * ε * (e + z.T) +
      comparisonConstant d * ε^3 * (|z.l| + z.T) := by
  have q := b.comparison ε hε h₀
  have hε₁ : ε ≤ 1 := by linarith only [h₀, d.ε₀_le]
  obtain ⟨hZ, hR, hU, hV⟩ := allowance_bounds d he b.phase.nonneg hε
  have hzero := (b.zero_bound he s q).trans hZ
  have hrest := (b.rest_bound hε s q).trans hR
  have hunits : (∑ u ∈ d.units, ((∫ x, d.H ε x ∂cut d z u) - d.H ε u +
      d.c * ((∫ x, truncated ε u x ∂cut d z u) +
        ∫ x in closedBall u (d.c₀ * ε), ‖x - u‖^2 ∂z.σ))) ≤
      d.units.card • allowance d z e ε := by
    refine Finset.sum_le_card_nsmul _ _ _ fun u hu => ?_
    exact ((s.facet u hu).integral_bound ((d.unit_iff u).mp hu) hε
      (b.units u hu) (q.unit_int u hu) (radius_lt hε h₀).le).trans hU
  have hvertices : (∑ p ∈ d.vertices, ((∫ x, d.H ε x ∂cut d z p) - d.H ε p)) ≤
      d.vertices.card • allowance d z e ε := by
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨g, v⟩ := s.vertex p hp
    exact (v.integral_bound hp hε hε₁ b.phase.nonneg (b.vertices p hp) (q.vertex_int p hp)
      (b.vertex_first p hp)).trans hV
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, nsmul_eq_mul] at hunits
  rw [Finset.sum_sub_distrib, nsmul_eq_mul] at hvertices
  calc
    _ ≤ (2 + (d.units.card : ℝ) + d.vertices.card) * allowance d z e ε := by
      unfold P S
      linarith only [hzero, hrest, hunits, hvertices, q.lower, q.partition, s.tile]
    _ = _ := by unfold comparisonConstant allowance; ring

/-- Equation (15) at every sufficiently small scale, with the same
constant multiplying the excess and the scaled phase deficit. -/
theorem second_moment (b : Bounds d z e) (he : 0 ≤ e)
    (hε : 0 < ε) (h₀ : ε < d.ε₀) (hsmall : comparisonConstant d * ε ≤ d.c)
    (s : Smoothing d ε) :
    S d z (d.c₀ * ε) ≤ momentConstant (comparisonConstant d) d.A d.c * (e + ε * z.T) := by
  obtain ⟨u, hu⟩ := d.units_nonempty
  have hl := first_moment hu (b.units u hu) (b.unit_first u hu) (s.facet u hu).inward hε
  have hε₁ : ε ≤ 1 := by linarith only [h₀, d.ε₀_le]
  exact absorb_normal (comparisonConstant_pos d).le d.A_pos.le d.c_pos hε hε₁ hsmall
    he b.phase.nonneg (P_nonneg d z hε) hl (comparison_bound b he hε h₀ s)

/-! ## Uniformity over Fourier pairs -/

/-- The samples may use averaged measures, but the excess always comes from
the original pair. The constant in (7) is chosen after the radius and
before the pair. -/
structure Uniform (d : Tests) (Z : Measure X → Measure X → Sample) : Prop where
  smoothing : ∀ ε : ℝ, 0 < ε → ε < d.ε₀ → Smoothing d ε
  bounds : ∀ γ ν, Pair γ ν → Bounds d (Z γ ν) (E ν)
  recovery : ∀ r : ℝ, 0 < r → r < 1 / 10 → ∃ R : ℝ, 0 ≤ R ∧
    ∀ γ ν, Pair γ ν → ∀ u ∈ d.units, Recovered (Z γ ν) (E ν) R r u

variable {Z : Measure X → Measure X → Sample}

/-- The phase deficit is bounded by a single multiple of the excess for
the whole family. No growth condition on the constants in (7) is needed. -/
theorem uniform_phase (a : Uniform d Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ν, Pair γ ν → (Z γ ν).T ≤ C * E ν := by
  let M := momentConstant (comparisonConstant d) d.A d.c
  let k := rho * d.A
  have hk : 0 < k := mul_pos (by unfold rho; norm_num) d.A_pos
  have hM : 0 < M := by
    unfold M momentConstant
    have := comparisonConstant_pos d
    have := d.A_pos
    have := d.c_pos
    positivity
  obtain ⟨ε, hε, h₀, _, hsmall, hkM⟩ :=
    exists_scale (comparisonConstant_pos d) d.A_pos.le d.c_pos hk d.ε₀_pos
  have hr := mul_pos d.c₀_pos hε
  have hr' := radius_lt hε h₀
  obtain ⟨R, hR, hrec⟩ := a.recovery (d.c₀ * ε) hr (by linarith only [hr'])
  let B := 2 * (recoveryConstant d R + k * M)
  have hB : 0 < B := by
    have hrho : 0 < rho := by unfold rho; norm_num
    have := d.A_pos
    unfold B recoveryConstant
    positivity
  refine ⟨2 * B + B^2, by positivity, ?_⟩
  intro γ ν hp
  have he := excess_nonneg ν
  have b := a.bounds γ ν hp
  have hS := second_moment b he hε h₀ hsmall (a.smoothing ε hε h₀)
  have hT := phase_bound b.phase b.units hr'.le (hrec γ ν hp)
  exact absorb_second hk.le hM.le hkM he b.phase.nonneg hS hT

/-- Part I estimates for the original measures. These allow the physical
and reciprocal localization constants to depend on the observation ball. -/
structure Localization (Z : Measure X → Measure X → Sample) : Prop where
  originγ : ∀ γ ν, Pair γ ν → γ.real {0} - 1 ≤ E ν
  originν : ∀ γ ν, Pair γ ν → ν.real {0} - 1 ≤ E ν
  physical : ∀ D : ℝ, 0 < D → ∃ G : ℝ, 0 ≤ G ∧
    ∀ γ ν, Pair γ ν → dev D L γ ≤ G * (Z γ ν).T
  reciprocal : ∀ D : ℝ, 0 < D → ∃ H : ℝ, 0 ≤ H ∧
    ∀ γ ν, Pair γ ν → dev D dual ν ≤ H * (E ν + (Z γ ν).T)

/-- The two localization estimates close as soon as the phase is controlled. -/
theorem Localization.stability (loc : Localization Z)
    {C : ℝ} (hC : 0 < C) (hT : ∀ γ ν, Pair γ ν → (Z γ ν).T ≤ C * E ν) :
    Stability := by
  intro D hD
  obtain ⟨G, hG, hg⟩ := loc.physical D hD
  obtain ⟨H, hH, hh⟩ := loc.reciprocal D hD
  refine ⟨2 + G * C + H * (1 + C), by positivity, ?_⟩
  intro γ ν hp
  have ht := hT γ ν hp
  unfold loss
  linarith only [loc.originγ γ ν hp, loc.originν γ ν hp, hg γ ν hp, hh γ ν hp,
    mul_le_mul_of_nonneg_left ht hG, mul_le_mul_of_nonneg_left ht hH]

end Absorption

/-- Linear stability from the uniform smoothing, recovery and localization estimates. -/
theorem stability_of_absorption {d : Absorption.Tests}
    {Z : Measure X → Measure X → Absorption.Sample}
    (a : Absorption.Uniform d Z) (loc : Absorption.Localization Z) : Stability := by
  obtain ⟨C, hC, hT⟩ := Absorption.uniform_phase a
  exact loc.stability hC hT

end
end Cell
