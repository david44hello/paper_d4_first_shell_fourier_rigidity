-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Cell.Lattices

@[expose] public section

/-! # Curvature of the facet term in the overlap expansion

The depth coordinate is positive towards the interior. In the scaled variables,
`F` is the second-order term of (12) up to the area constant. The open cuts of
its eight scalar summands give the exact Hessian of `smoothF`. The last two
theorems deduce the losses in (11) from bounds on the scaled remainders.
-/

namespace Cell

open MeasureTheory Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section

/-- The contribution of one sign triple to the second-order term in (12). -/
def facetIntegral (a q : ℝ) : ℝ :=
  ∫ l in (0 : ℝ)..max a 0, min l (a - l + q)

private theorem sq_posPart_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    simp [max_eq_right (le_of_lt hu)]
  · rw [hasDerivAt_iff_tendsto_slope_zero, max_self, mul_zero]
    have ht : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa only [max_self] using
        (show ContinuousAt (fun t : ℝ => max t 0) 0 by fun_prop).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, smul_eq_mul]
    rcases le_total t 0 with ht | ht
    · simp [max_eq_right ht]
    · rw [max_eq_left ht]
      field_simp
  · rw [max_eq_left h.le]
    have hd := (hasDerivAt_id' x).pow 2
    norm_num at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    exact congrArg (· ^ 2) (max_eq_left (le_of_lt hu))

/-- A single formula, including the empty slice and both endpoints of the moving cut. -/
theorem facetIntegral_eq (a q : ℝ) :
    facetIntegral a q = (max a 0)^2 / 2 -
      ((max (max a 0 - q) 0)^2 - (max (-max a 0 - q) 0)^2) / 4 := by
  rcases le_total a 0 with ha | ha
  · simp [facetIntegral, max_eq_right ha]
  rw [facetIntegral, max_eq_left ha]
  let P := fun l : ℝ => l^2 / 2 - (max (2*l - a - q) 0)^2 / 4
  have hd (l : ℝ) : HasDerivAt P (min l (a - l + q)) l := by
    have h₁ := hasDerivAt_id' l
    have h₂ := (sq_posPart_deriv (2*l - a - q)).comp l
      (((h₁.const_mul 2).sub_const a).sub_const q)
    convert ((h₁.pow 2).div_const 2).sub (h₂.div_const 4) using 1
    · rfl
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    rcases le_total l (a - l + q) with hl | hl
    · rw [min_eq_left hl, max_eq_right (by linarith : 2*l - a - q ≤ 0)]
      ring
    · rw [min_eq_right hl, max_eq_left (by linarith : 0 ≤ 2*l - a - q)]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun l : ℝ => min l (a - l + q)) by fun_prop).intervalIntegrable _ _)]
  dsimp [P]
  rw [show 2*a - a = a by ring, mul_zero, zero_sub]
  ring

/-- For a nonempty slice the two outer pieces are affine and the middle is quadratic. -/
theorem facetIntegral_pieces {a : ℝ} (ha : 0 ≤ a) (q : ℝ) :
    facetIntegral a q = if q ≤ -a then a^2 / 2 + a*q else
      if q ≤ a then a^2 / 2 - (a - q)^2 / 4 else a^2 / 2 := by
  rw [facetIntegral_eq, max_eq_left ha]
  split_ifs with hl hr
  · rw [max_eq_left (by linarith : 0 ≤ a - q), max_eq_left (by linarith : 0 ≤ -a - q)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a - q), max_eq_right (by linarith : -a - q ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : a - q ≤ 0), max_eq_right (by linarith : -a - q ≤ 0)]
    ring

/-- The length of the portion of the slice on which the second affine function wins. -/
def facetSlope (a q : ℝ) : ℝ := min (max a 0) (max ((a - q) / 2) 0)

theorem hasDerivAt_facetIntegral (a q : ℝ) :
    HasDerivAt (facetIntegral a) (facetSlope a q) q := by
  rcases le_total a 0 with ha | ha
  · simpa [show facetIntegral a = fun _ => 0 by ext; simp [facetIntegral, max_eq_right ha],
      facetSlope, max_eq_right ha, min_eq_left (le_max_right _ (0 : ℝ))] using
      (hasDerivAt_const q (0 : ℝ))
  have hd (b : ℝ) := (sq_posPart_deriv (b - q)).comp q ((hasDerivAt_id' q).const_sub b)
  have h := (((hd a).sub (hd (-a))).div_const 4).const_sub (a^2 / 2)
  rw [show facetIntegral a = fun u => a^2 / 2 -
    ((max (a - u) 0)^2 - (max (-a - u) 0)^2) / 4 by
      ext u; rw [facetIntegral_eq, max_eq_left ha]]
  convert h using 1
  · rfl
  rw [facetSlope, max_eq_left ha]
  rcases le_total q (-a) with hq | hq
  · rw [max_eq_left (by linarith : 0 ≤ a - q), max_eq_left (by linarith : 0 ≤ -a - q),
      min_eq_left (le_max_of_le_left (by linarith))]
    ring
  rw [max_eq_right (by linarith : -a - q ≤ 0)]
  rcases le_total q a with hq' | hq'
  · rw [max_eq_left (by linarith : 0 ≤ a - q), max_eq_left (by linarith : 0 ≤ (a - q) / 2),
      min_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith : a - q ≤ 0),
      max_eq_right (by linarith : (a - q) / 2 ≤ 0), min_eq_right ha]
    ring

theorem deriv_facetIntegral (a : ℝ) : deriv (facetIntegral a) = facetSlope a :=
  funext fun q => (hasDerivAt_facetIntegral a q).deriv

/-- The derivative is the length of the active interval, including when the slice is empty. -/
theorem facetIntegral_deriv_length (a q : ℝ) :
    deriv (facetIntegral a) q =
      volume.real {l : ℝ | 0 < l ∧ l < a ∧ a + q < 2*l} := by
  have hI : {l : ℝ | 0 < l ∧ l < a ∧ a + q < 2*l} = Ioo (max 0 ((a+q)/2)) a := by
    ext l
    simp only [Set.mem_ofPred_eq, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨hl, hr, hq⟩
      exact ⟨⟨hl, by linarith⟩, hr⟩
    · rintro ⟨⟨hl, hq⟩, hr⟩
      exact ⟨hl, hr, by linarith⟩
  rw [deriv_facetIntegral, facetSlope, hI, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal']
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, min_eq_left (le_max_right _ _),
      max_eq_right (sub_nonpos.mpr (ha.trans (le_max_left _ _)))]
  rw [max_eq_left ha]
  rcases le_total q (-a) with h | h
  · rw [max_eq_left (by linarith : (a+q)/2 ≤ 0), sub_zero, max_eq_left ha,
      min_eq_left (le_max_of_le_left (by linarith))]
  rw [max_eq_right (by linarith : 0 ≤ (a+q)/2),
    show a - (a+q)/2 = (a-q)/2 by ring]
  exact min_eq_right (max_le (by linarith) ha)

theorem continuous_facetSlope : Continuous (fun p : ℝ × ℝ => facetSlope p.1 p.2) := by
  unfold facetSlope
  fun_prop

theorem hasDerivAt_facetSlope_inside {a q : ℝ} (hq : |q| < a) :
    HasDerivAt (facetSlope a) (-1 / 2) q := by
  have h := ((hasDerivAt_id' q).const_sub a).div_const 2
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_abs.continuousAt.eventually (gt_mem_nhds hq))] with u hu
  obtain ⟨hl, hr⟩ := abs_lt.mp hu
  dsimp [facetSlope]
  rw [max_eq_left (by linarith : 0 ≤ a), max_eq_left (by linarith : 0 ≤ (a - u) / 2),
    min_eq_right (by linarith)]

theorem hasDerivAt_facetSlope_outside {a q : ℝ} (hq : a < |q|) :
    HasDerivAt (facetSlope a) 0 q := by
  rcases lt_abs.mp hq with h | h
  · apply (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    dsimp [facetSlope]
    rw [max_eq_right (by linarith : (a - u) / 2 ≤ 0), min_eq_right (le_max_right _ _)]
  · apply (hasDerivAt_const q (max a 0)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show q < -a by linarith)] with u hu
    dsimp [facetSlope]
    exact min_eq_left (max_le_max (by linarith) le_rfl)

theorem facetIntegral_nonpos {a : ℝ} (ha : a ≤ 0) :
    facetIntegral a = fun _ => 0 := by
  ext
  simp [facetIntegral, max_eq_right ha]

/-- All classical second derivatives away from the two corners of the slope. -/
theorem facetIntegral_second {a q : ℝ} (h : a ≤ 0 ∨ |q| ≠ a) :
    HasDerivAt (deriv (facetIntegral a)) (if |q| < a then -1/2 else 0) q := by
  rcases h with ha | h
  · rw [facetIntegral_nonpos ha, ite_eq_right (not_lt.mpr (ha.trans (abs_nonneg q)))]
    rw [show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from
      funext fun u => (hasDerivAt_const u (0 : ℝ)).deriv]
    exact hasDerivAt_const q 0
  rw [deriv_facetIntegral]
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h]
    exact hasDerivAt_facetSlope_inside h
  · rw [ite_eq_right (not_lt.mpr h.le)]
    exact hasDerivAt_facetSlope_outside h

private theorem unequal_slopes {f : ℝ → ℝ} {x l r : ℝ} (hne : l ≠ r)
    (hl : ∀ᶠ t : ℝ in 𝓝[<] 0, f (x+t) - f x = l*t)
    (hr : ∀ᶠ t : ℝ in 𝓝[>] 0, f (x+t) - f x = r*t) :
    ¬DifferentiableAt ℝ f x := by
  intro hf
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt
  have h₁ : Tendsto (fun _ : ℝ => l) (𝓝[<] 0) (𝓝 (deriv f x)) := by
    apply (hd.mono_left (nhdsLT_le_nhdsNE 0)).congr'
    filter_upwards [hl, self_mem_nhdsWithin] with t ht ht'
    have ht₀ : t ≠ 0 := ne_of_lt ht'
    simp only [ht, smul_eq_mul]
    field_simp
  have h₂ : Tendsto (fun _ : ℝ => r) (𝓝[>] 0) (𝓝 (deriv f x)) := by
    apply (hd.mono_left (nhdsGT_le_nhdsNE 0)).congr'
    filter_upwards [hr, self_mem_nhdsWithin] with t ht ht'
    have ht₀ : t ≠ 0 := ne_of_gt ht'
    simp only [ht, smul_eq_mul]
    field_simp
  exact hne ((tendsto_nhds_unique tendsto_const_nhds h₁).trans
    (tendsto_nhds_unique h₂ tendsto_const_nhds))

/-- For positive depth there is no classical second derivative at either endpoint. -/
theorem facetIntegral_corner {a q : ℝ} (ha : 0 < a) (hq : |q| = a) :
    ¬DifferentiableAt ℝ (deriv (facetIntegral a)) q := by
  rw [deriv_facetIntegral]
  have hi {u : ℝ} (hl : -a ≤ u) (hr : u ≤ a) : facetSlope a u = (a-u)/2 := by
    rw [facetSlope, max_eq_left ha.le, max_eq_left (by linarith : 0 ≤ (a-u)/2)]
    exact min_eq_right (by linarith)
  have hl {u : ℝ} (h : u ≤ -a) : facetSlope a u = a := by
    rw [facetSlope, max_eq_left ha.le]
    exact min_eq_left (le_max_of_le_left (by linarith))
  have hr {u : ℝ} (h : a ≤ u) : facetSlope a u = 0 := by
    rw [facetSlope, max_eq_left ha.le, max_eq_right (by linarith : (a-u)/2 ≤ 0),
      min_eq_right ha.le]
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h] at hq
    subst q
    apply unequal_slopes (l := -1/2) (r := 0) (by norm_num)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (neg_lt_zero.mpr ha))] with t ht ht'
      change t < 0 at ht
      change -a < t at ht'
      rw [hi (by linarith : -a ≤ a+t) (by linarith), hr le_rfl]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [hr (by linarith : a ≤ a+t), hr le_rfl, sub_self, zero_mul]
  · rw [abs_of_nonpos h] at hq
    rw [show q = -a by linarith]
    apply unequal_slopes (l := 0) (r := -1/2) (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t < 0 at ht
      rw [hl (by linarith : -a+t ≤ -a), hl le_rfl, sub_self, zero_mul]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds ha)] with t ht ht'
      change 0 < t at ht
      change t < a at ht'
      rw [hi (by linarith : -a ≤ -a+t) (by linarith), hl le_rfl]
      ring

/-- The derivative is continuous even at the breakpoints, and is globally 1/2-Lipschitz. -/
theorem facetSlope_lipschitz (a q r : ℝ) :
    |facetSlope a q - facetSlope a r| ≤ |q - r| / 2 := by
  have hmin (x y c : ℝ) : |min c x - min c y| ≤ |x - y| := by
    rw [min_comm c x, min_comm c y, abs_sub_comm x y, abs_sub_comm (min x c) (min y c)]
    simpa only [max_neg_neg, neg_sub_neg] using
      abs_max_sub_max_le_abs (-x) (-y) (-c)
  refine (hmin _ _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
  rw [show (a-q)/2 - (a-r)/2 = -(q-r)/2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Tangential coordinates at the facet with normal the first coordinate vector. -/
abbrev FacetSpace := EuclideanSpace ℝ (Fin 3)

/-- The eight choices of signs for the faces of the octahedral section. -/
abbrev FacetSigns := Bool × Bool × Bool



/-- Scalar product with a sign triple. -/
def signDot (s : FacetSigns) (b : FacetSpace) : ℝ :=
  signValue s.1 * b 0 + signValue s.2.1 * b 1 + signValue s.2.2 * b 2

theorem signDot_sub (s : FacetSigns) (b c : FacetSpace) :
    signDot s (b - c) = signDot s b - signDot s c := by
  simp only [signDot, PiLp.sub_apply]
  ring

theorem signDot_line (s : FacetSigns) (b v : FacetSpace) (t : ℝ) :
    signDot s (b + t • v) = signDot s b + t * signDot s v := by
  simp only [signDot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The exact frame identity for the eight normals. -/
theorem sum_signDot_sq (v : FacetSpace) :
    ∑ s : FacetSigns, signDot s v ^ 2 = 8 * ‖v‖ ^ 2 := by
  simp [FacetSigns, Fintype.sum_prod_type, signDot, signValue,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs]
  ring

/-- The quadratic form of the smoothed tangential Hessian with slab masses `w`. -/
def facetQuadratic (w : FacetSigns → ℝ) (v : FacetSpace) : ℝ :=
  ∑ s, (-1 / 2 : ℝ) * w s * signDot s v ^ 2

theorem facetQuadratic_le {w : FacetSigns → ℝ} {m : ℝ} (hw : ∀ s, m ≤ w s)
    (v : FacetSpace) : facetQuadratic w v ≤ -4 * m * ‖v‖^2 := by
  calc
    facetQuadratic w v ≤ ∑ s, (-1 / 2 : ℝ) * m * signDot s v ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left (hw s) (by norm_num))
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, sum_signDot_sq]; ring

theorem facetQuadratic_neg {w : FacetSigns → ℝ} (hw : ∀ s, 0 < w s)
    {v : FacetSpace} (hv : v ≠ 0) : facetQuadratic w v < 0 := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  apply lt_of_le_of_lt (facetQuadratic_le (fun i => hs i (Finset.mem_univ _)) v)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hw s))
    (pow_pos (norm_pos_iff.mpr hv) 2)

/-- The complete second-order term of (12) before multiplication by the area constant. -/
def F (a : ℝ) (b : FacetSpace) : ℝ :=
  ∑ s : FacetSigns, facetIntegral a (signDot s b)

/-- Degree two homogeneity under the rescaling used in the facet expansion. -/
theorem F_smul {r : ℝ} (hr : 0 ≤ r) (a : ℝ) (b : FacetSpace) :
    F (r * a) (r • b) = r^2 * F a b := by
  unfold F
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs : signDot s (r • b) = r * signDot s b := by
    simp only [signDot, PiLp.smul_apply, smul_eq_mul]
    ring
  have hm (x : ℝ) : max (r * x) 0 = r * max x 0 := by
    rw [mul_max_of_nonneg _ _ hr, mul_zero]
  rw [hs, facetIntegral_eq, facetIntegral_eq, hm, ← mul_sub, hm, ← mul_neg, ← mul_sub, hm]
  ring

/-- Projection onto the last three coordinates in the scaled variables. -/
def facetTail (x : X) : FacetSpace := WithLp.toLp 2 (fun i => x i.succ)

@[fun_prop] theorem continuous_facetTail : Continuous facetTail := by
  unfold facetTail
  fun_prop

@[fun_prop] theorem continuous_signDot (s : FacetSigns) : Continuous (signDot s) := by
  unfold signDot
  fun_prop

@[fun_prop] theorem continuous_facetIntegral :
    Continuous (fun p : ℝ × ℝ => facetIntegral p.1 p.2) := by
  simp_rw [facetIntegral_eq]
  fun_prop

/-- Convolution in the scaled variables, with the first coordinate measuring depth. -/
def smoothF (β : X → ℝ) (a : ℝ) (b : FacetSpace) : ℝ :=
  ∫ x : X, F (a - x 0) (b - facetTail x) * β x

/-- Contribution from one sign after smoothing, as a function of the scalar projection. -/
def smoothFacet (β : X → ℝ) (s : FacetSigns) (a q : ℝ) : ℝ :=
  ∫ x : X, facetIntegral (a - x 0) (q - signDot s (facetTail x)) * β x

/-- The weight is precisely the mass of the open slab where the cut is interior. -/
def facetWeight (β : X → ℝ) (s : FacetSigns) (a q : ℝ) : ℝ :=
  ∫ x : X, if |q - signDot s (facetTail x)| < a - x 0 then β x else 0

private def normalAxis (r : ℝ) : X := PiLp.single 2 0 r

private theorem normalAxis_zero (r : ℝ) : normalAxis r 0 = r := by
  simp [normalAxis]

private theorem signDot_normalAxis (s : FacetSigns) (r : ℝ) :
    signDot s (facetTail (normalAxis r)) = 0 := by
  simp [signDot, facetTail, normalAxis]

/-- The boundary of a moving cut has zero four-dimensional volume. -/
private theorem ae_off_plane (s : FacetSigns) (c d : ℝ) :
    ∀ᵐ x : X, x 0 + c * signDot s (facetTail x) ≠ d := by
  let f : X →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0 + c * signDot s (facetTail x)
      map_add' := by
        intro x y
        simp [facetTail, signDot]
        ring
      map_smul' := by
        intro r x
        simp [facetTail, signDot]
        ring }
  let H := AffineSubspace.mk' (normalAxis d) (LinearMap.ker f)
  have hmem (x : X) : x ∈ H ↔ x 0 + c * signDot s (facetTail x) = d := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp [f, normalAxis_zero, signDot_normalAxis]
  have hne : H ≠ ⊤ := by
    intro h
    have h' := (hmem (normalAxis (d+1))).mp (by rw [h]; trivial)
    rw [normalAxis_zero, signDot_normalAxis] at h'
    linarith
  rw [ae_iff]
  simp only [not_not, ← hmem]
  exact volume.addHaar_affineSubspace H hne

private theorem ae_off_cut (s : FacetSigns) (a q : ℝ) :
    ∀ᵐ x : X, |q - signDot s (facetTail x)| ≠ a - x 0 := by
  filter_upwards [ae_off_plane s (-1) (a-q), ae_off_plane s 1 (a+q)] with x h₁ h₂
  intro h
  rcases abs_cases (q - signDot s (facetTail x)) with hq | hq
  · apply h₁; linarith
  · apply h₂; linarith

private theorem open_cut (s : FacetSigns) (a q : ℝ) :
    IsOpen {x : X | |q - signDot s (facetTail x)| < a - x 0} :=
  isOpen_lt (by fun_prop) (by fun_prop)

variable {β : X → ℝ}

private theorem cut_integrable (hβ : Continuous β) (hc : HasCompactSupport β)
    (s : FacetSigns) (a q : ℝ) :
    Integrable (fun x : X => if |q - signDot s (facetTail x)| < a - x 0
      then β x else 0) := by
  exact (hβ.integrable_of_hasCompactSupport hc).indicator (open_cut s a q).measurableSet

private theorem facet_integrable (hβ : Continuous β) (hc : HasCompactSupport β)
    (s : FacetSigns) (a q : ℝ) :
    Integrable (fun x : X => facetIntegral (a - x 0) (q - signDot s (facetTail x)) * β x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_facetIntegral.comp
      (show Continuous (fun x : X => (a - x 0, q - signDot s (facetTail x))) by fun_prop)).mul hβ
  · exact hc.mul_left (f := fun x : X => facetIntegral (a - x 0) (q - signDot s (facetTail x)))

theorem smoothF_eq_sum (hβ : Continuous β) (hc : HasCompactSupport β)
    (a : ℝ) (b : FacetSpace) :
    smoothF β a b = ∑ s, smoothFacet β s a (signDot s b) := by
  simp only [smoothF, F, signDot_sub, Finset.sum_mul, smoothFacet]
  exact integral_finsetSum _ (fun s _ => facet_integrable hβ hc s a (signDot s b))

/-- Differentiation in the projected tangential variable through the convolution. -/
theorem hasDerivAt_smoothFacet (hβ : Continuous β) (hc : HasCompactSupport β)
    (s : FacetSigns) (a q : ℝ) :
    HasDerivAt (smoothFacet β s a)
      (∫ x : X, facetSlope (a - x 0) (q - signDot s (facetTail x)) * β x) q := by
  let G := fun u (x : X) => facetSlope (a - x 0) (u - signDot s (facetTail x)) * β x
  have hG (u : ℝ) : Continuous (G u) :=
    (continuous_facetSlope.comp
      (show Continuous (fun x : X => (a - x 0, u - signDot s (facetTail x))) by fun_prop)).mul hβ
  have hi : Integrable (fun x : X => max (a - x 0) 0 * |β x|) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hc.abs.mul_left (f := fun x : X => max (a - x 0) 0))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u (x : X) => facetIntegral (a - x 0) (u - signDot s (facetTail x)) * β x)
    (F' := G) (x₀ := q) univ_mem
    (Eventually.of_forall fun u => (facet_integrable hβ hc s a u).aestronglyMeasurable)
    (facet_integrable hβ hc s a q) (hG q).aestronglyMeasurable ?_ hi ?_).2
  · refine Eventually.of_forall fun x u _ => ?_
    dsimp [G, facetSlope]
    rw [abs_mul, abs_of_nonneg (le_min (le_max_right _ _) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
  · refine Eventually.of_forall fun x u _ => ?_
    have hd := (hasDerivAt_facetIntegral (a - x 0) (u - signDot s (facetTail x))).comp u
      ((hasDerivAt_id' u).sub_const (signDot s (facetTail x)))
    rw [mul_one] at hd
    exact hd.mul_const (β x)

private theorem facetSlope_shift (a q r z : ℝ) (h : |q - r| ≠ a) :
    HasDerivAt (fun u => facetSlope a (u - r) * z)
      ((-1 / 2) * if |q - r| < a then z else 0) q := by
  have hq := (hasDerivAt_id' q).sub_const r
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h]
    have hd := (hasDerivAt_facetSlope_inside h).comp q hq
    rw [mul_one] at hd
    exact hd.mul_const z
  · rw [ite_eq_right (not_lt.mpr h.le), mul_zero]
    have hd := ((hasDerivAt_facetSlope_outside h).comp q hq).mul_const z
    rw [zero_mul, zero_mul] at hd
    exact hd

/-- The a.e. second derivative integrates without a boundary term. The bound on
difference quotients follows from the global Lipschitz estimate for the slope. -/
theorem hasDerivAt_deriv_smoothFacet (hβ : Continuous β) (hc : HasCompactSupport β)
    (s : FacetSigns) (a q : ℝ) :
    HasDerivAt (deriv (smoothFacet β s a)) ((-1 / 2) * facetWeight β s a q) q := by
  let G := fun u (x : X) => facetSlope (a - x 0) (u - signDot s (facetTail x)) * β x
  have hG (u : ℝ) : Continuous (G u) :=
    (continuous_facetSlope.comp
      (show Continuous (fun x : X => (a - x 0, u - signDot s (facetTail x))) by fun_prop)).mul hβ
  have hi : Integrable (G q) := (hG q).integrable_of_hasCompactSupport
    (hc.mul_left (f := fun x : X => facetSlope (a - x 0) (q - signDot s (facetTail x))))
  rw [show deriv (smoothFacet β s a) = fun u => ∫ x : X, G u x from
    funext fun u => (hasDerivAt_smoothFacet hβ hc s a u).deriv, facetWeight,
    ← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := G) (x₀ := q) univ_mem
    (Eventually.of_forall fun u => (hG u).aestronglyMeasurable) hi
    ((cut_integrable hβ hc s a q).const_mul (-1 / 2)).aestronglyMeasurable
    ?_ (hβ.integrable_of_hasCompactSupport hc) ?_).2
  · refine Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    dsimp only [G]
    rw [Real.coe_nnabs, Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, mul_comm _ |β x|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (facetSlope_lipschitz _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    linarith [abs_nonneg (u - v)]
  · filter_upwards [ae_off_cut s a q] with x hx
    exact facetSlope_shift _ _ _ _ hx

/-- Moving the cut changes its mass continuously, since its two boundary planes are null. -/
theorem continuous_facetWeight (hβ : Continuous β) (hc : HasCompactSupport β)
    (s : FacetSigns) : Continuous fun p : ℝ × ℝ => facetWeight β s p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine continuousAt_of_dominated
    (F := fun u : ℝ × ℝ => fun x : X =>
      if |u.2 - signDot s (facetTail x)| < u.1 - x 0 then β x else 0)
    (Eventually.of_forall fun u => (cut_integrable hβ hc s u.1 u.2).aestronglyMeasurable)
    ?_ (hβ.integrable_of_hasCompactSupport hc).norm ?_
  · refine Eventually.of_forall fun u => Eventually.of_forall fun x => ?_
    split_ifs <;> simp
  · filter_upwards [ae_off_cut s p.1 p.2] with x hx
    have h₁ : Continuous (fun u : ℝ × ℝ => |u.2 - signDot s (facetTail x)|) := by fun_prop
    have h₂ : Continuous (fun u : ℝ × ℝ => u.1 - x 0) := by fun_prop
    rcases lt_or_gt_of_ne hx with h | h
    · apply (continuousAt_const (y := β x)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt h₁ h₂).mem_nhds h] with u hu
      exact ite_eq_left hu
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt h₂ h₁).mem_nhds h] with u hu
      exact ite_eq_right (not_lt.mpr (le_of_lt hu))

/-- Each active region reaches arbitrarily close to the origin along the inward axis. -/
theorem facetWeight_pos (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0) (s : FacetSigns) : 0 < facetWeight β s 0 0 := by
  let S := {x : X | |0 - signDot s (facetTail x)| < 0 - x 0} ∩ {x | 0 < β x}
  have ho : IsOpen S := (open_cut s 0 0).inter (isOpen_lt continuous_const hβ)
  have hne : S.Nonempty := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hβ.continuousAt.preimage_mem_nhds
      (lt_mem_nhds hp))
    refine ⟨normalAxis (-r/2), ?_, hball ?_⟩
    · simp only [Set.mem_ofPred_eq, signDot_normalAxis, normalAxis_zero, sub_zero, abs_zero]
      linarith
    · rw [Metric.mem_ball, dist_zero_right, normalAxis, PiLp.norm_single, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  unfold facetWeight
  refine (integral_pos_iff_support_of_nonneg ?_ (cut_integrable hβ hc s 0 0)).mpr
    (lt_of_lt_of_le (ho.measure_pos volume hne) (measure_mono ?_))
  · intro x
    change 0 ≤ if _ then β x else 0
    split_ifs <;> simp [hn x]
  · intro x hx
    have hcut : |0 - signDot s (facetTail x)| < 0 - x 0 := hx.1
    exact Function.mem_support.mpr (by rw [ite_eq_left hcut]; exact ne_of_gt hx.2)

/-- First directional derivative of the full convolution along a tangential line. -/
theorem hasDerivAt_smoothF_line (hβ : Continuous β) (hc : HasCompactSupport β)
    (a : ℝ) (b v : FacetSpace) (t : ℝ) :
    HasDerivAt (fun u : ℝ => smoothF β a (b + u • v))
      (∑ s, deriv (smoothFacet β s a) (signDot s b + t * signDot s v) * signDot s v) t := by
  simp_rw [smoothF_eq_sum hβ hc, signDot_line]
  apply HasDerivAt.fun_sum
  intro s _
  have hd := hasDerivAt_smoothFacet hβ hc s a (signDot s b + t * signDot s v)
  rw [hd.deriv]
  have hl := ((hasDerivAt_id' t).mul_const (signDot s v)).const_add (signDot s b)
  rw [one_mul] at hl
  exact hd.comp t hl

/-- Tangential Hessian evaluated on a direction twice, at any point on the line. -/
theorem hasDerivAt_deriv_smoothF_line (hβ : Continuous β) (hc : HasCompactSupport β)
    (a : ℝ) (b v : FacetSpace) (t : ℝ) :
    HasDerivAt (deriv fun u : ℝ => smoothF β a (b + u • v))
      (facetQuadratic (fun s => facetWeight β s a (signDot s (b + t • v))) v) t := by
  rw [show (deriv fun u : ℝ => smoothF β a (b + u • v)) =
    fun z => ∑ s, deriv (smoothFacet β s a) (signDot s b + z * signDot s v) * signDot s v from
      funext fun z => (hasDerivAt_smoothF_line hβ hc a b v z).deriv]
  unfold facetQuadratic
  apply HasDerivAt.fun_sum
  intro s _
  dsimp only
  rw [signDot_line, sq, ← mul_assoc]
  have hl := ((hasDerivAt_id' t).mul_const (signDot s v)).const_add (signDot s b)
  rw [one_mul] at hl
  exact ((hasDerivAt_deriv_smoothFacet hβ hc s a _).comp t hl).mul_const _

theorem smoothF_second_deriv_neg (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0) {v : FacetSpace} (hv : v ≠ 0) :
    deriv (deriv fun t : ℝ => smoothF β 0 (t • v)) 0 < 0 := by
  have hd := (hasDerivAt_deriv_smoothF_line hβ hc 0 0 v 0).deriv
  simp only [zero_add, zero_smul, show ∀ s, signDot s 0 = 0 by simp [signDot]] at hd
  exact hd.trans_lt (facetQuadratic_neg (facetWeight_pos hβ hc hn hp) hv)

attribute [local irreducible] facetWeight smoothF smoothFacet

/-- The eight weights have a uniform positive lower bound near the facet center.
-/
theorem facetWeight_uniform (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ p : ℝ × FacetSpace in 𝓝 0, ∀ s,
      m ≤ facetWeight β s p.1 (signDot s p.2) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ
    (fun s => facetWeight β s 0 0) Finset.univ_nonempty
  have hm := half_pos (facetWeight_pos hβ hc hn hp s)
  refine ⟨_, hm, eventually_all.mpr fun i => ?_⟩
  have hcont : Continuous (fun p : ℝ × FacetSpace => facetWeight β i p.1 (signDot i p.2)) :=
    (continuous_facetWeight hβ hc i).comp
      (show Continuous (fun p : ℝ × FacetSpace => (p.1, signDot i p.2)) by fun_prop)
  have hlt : facetWeight β s 0 0 / 2 <
      facetWeight β i (0 : ℝ × FacetSpace).1 (signDot i (0 : ℝ × FacetSpace).2) := by
    simp only [Prod.fst_zero, Prod.snd_zero, show signDot i 0 = 0 by simp [signDot]]
    exact (half_lt_self (facetWeight_pos hβ hc hn hp s)).trans_le (hs i (Finset.mem_univ _))
  have hev : ∀ᶠ p : ℝ × FacetSpace in 𝓝 0,
      facetWeight β s 0 0 / 2 < facetWeight β i p.1 (signDot i p.2) :=
    (isOpen_lt (continuous_const (y := facetWeight β s 0 0 / 2)) hcont).mem_nhds
      (x := (0 : ℝ × FacetSpace)) hlt
  exact hev.mono fun _ h => h.le

/-- The smoothed term is twice continuously differentiable in the tangential variables. -/
theorem contDiff_smoothF (hβ : Continuous β) (hc : HasCompactSupport β) (a : ℝ) :
    ContDiff ℝ 2 (smoothF β a) := by
  have hcd (s : FacetSigns) : ContDiff ℝ 2 (smoothFacet β s a) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun q => (hasDerivAt_smoothFacet hβ hc s a q).differentiableAt,
      fun h => by simp at h, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun q => (hasDerivAt_deriv_smoothFacet hβ hc s a q).differentiableAt, ?_⟩
    rw [show deriv (deriv (smoothFacet β s a)) = fun q => (-1 / 2) * facetWeight β s a q from
      funext fun q => (hasDerivAt_deriv_smoothFacet hβ hc s a q).deriv]
    have hw := (continuous_facetWeight hβ hc s).comp
      (show Continuous (fun q : ℝ => (a, q)) by fun_prop)
    exact (continuous_const (y := (-1 / 2 : ℝ))).mul hw
  rw [show smoothF β a = fun b => ∑ s, smoothFacet β s a (signDot s b) from
    funext (smoothF_eq_sum hβ hc a)]
  apply ContDiff.sum
  intro s _
  exact (hcd s).comp (show ContDiff ℝ 2 (signDot s) by unfold signDot; fun_prop)

private theorem hasDerivAt_tangent_line {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Y → Z} (hf : Differentiable ℝ f)
    (b v : Y) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (b + u • v)) (fderiv ℝ f (b + t • v) v) t := by
  have hl : HasDerivAt (fun u : ℝ => b + u • v) v t := by
    simpa using! ((hasDerivAt_id' t).smul_const v).const_add b
  exact (hf _).hasFDerivAt.comp_hasDerivAt_of_eq t hl rfl

set_option maxHeartbeats 800000 in
private theorem hessian_line {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℝ} (hcd : ContDiff ℝ 2 f) (b v : Y) (t : ℝ) :
    HasDerivAt (deriv fun u : ℝ => f (b + u • v))
      (fderiv ℝ (fderiv ℝ f) (b + t • v) v v) t := by
  have hd := hcd.differentiable (by norm_num)
  have hd' := (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [show (deriv fun u : ℝ => f (b + u • v)) = fun u => fderiv ℝ f (b + u • v) v from
    funext fun u => (hasDerivAt_tangent_line hd b v u).deriv]
  have h₂ := (hasDerivAt_tangent_line hd' b v t).clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero] at h₂
  exact h₂

/-- The ordinary Fréchet Hessian evaluated on a repeated tangential direction. -/
theorem smoothF_hessian (hβ : Continuous β) (hc : HasCompactSupport β)
    (a : ℝ) (b v : FacetSpace) :
    fderiv ℝ (fderiv ℝ (smoothF β a)) b v v =
      facetQuadratic (fun s => facetWeight β s a (signDot s b)) v := by
  simpa only [zero_smul, add_zero] using
    (hessian_line (contDiff_smoothF hβ hc a) b v 0).unique
      (hasDerivAt_deriv_smoothF_line hβ hc a b v 0)

/-- Tangential reversal keeping depth fixed. -/
private def reverseTail (x : X) : X :=
  WithLp.toLp 2 fun i => if i = 0 then x i else -x i

private theorem reverseTail_involution (x : X) : reverseTail (reverseTail x) = x := by
  ext i
  by_cases hi : i = 0 <;> simp [reverseTail, hi]

private def tailReflection : X ≃ₗᵢ[ℝ] X where
  toFun := reverseTail
  invFun := reverseTail
  left_inv := reverseTail_involution
  right_inv := reverseTail_involution
  map_add' := by
    intro x y
    ext i
    by_cases hi : i = 0 <;> simp [reverseTail, hi, add_comm]
  map_smul' := by
    intro c x
    ext i
    by_cases hi : i = 0 <;> simp [reverseTail, hi]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0 <;> simp [reverseTail, hi]

theorem F_neg (a : ℝ) (b : FacetSpace) : F a (-b) = F a b := by
  let e : FacetSigns ≃ FacetSigns :=
    { toFun := fun s => (!s.1, !s.2.1, !s.2.2)
      invFun := fun s => (!s.1, !s.2.1, !s.2.2)
      left_inv := by intro s; simp
      right_inv := by intro s; simp }
  have he (i : Bool) : signValue (!i) = -signValue i := by cases i <;> simp [signValue]
  refine Fintype.sum_equiv e _ _ (fun s => ?_)
  simp [e, signDot, he]

/-- Radial smoothing preserves tangential evenness. -/
theorem smoothF_neg (hr : ∀ x y : X, ‖x‖ = ‖y‖ → β x = β y)
    (a : ℝ) (b : FacetSpace) : smoothF β a (-b) = smoothF β a b := by
  unfold smoothF
  rw [← tailReflection.measurePreserving.integral_comp
    tailReflection.toMeasurableEquiv.measurableEmbedding
    (fun x : X => F (a - x 0) (-b - facetTail x) * β x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hn : tailReflection x 0 = x 0 := by change reverseTail x 0 = _; simp [reverseTail]
  have ht : facetTail (tailReflection x) = -facetTail x := by
    change facetTail (reverseTail x) = _
    ext i
    simp [facetTail, reverseTail]
  dsimp only
  rw [hr _ _ (tailReflection.norm_map x), hn, ht,
    show -b - -facetTail x = -(b - facetTail x) by abel, F_neg]

/-- A one-dimensional curvature estimate, used on each segment from the facet center. -/
private theorem quadratic_loss {g : ℝ → ℝ} {k : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (h0 : deriv g 0 = 0) (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv g) t ≤ -2 * k) :
    k ≤ g 0 - g 1 := by
  have haux {f : ℝ → ℝ} (hf : Differentiable ℝ f)
      (hle : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≤ 0) :
      ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ f 0 := by
    have hm := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      hf.continuous.continuousOn hf.differentiableOn (fun t ht => hle t (interior_subset ht))
    exact fun _ ht => hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hd (t : ℝ) : HasDerivAt (fun u => deriv g u + 2*k*u) (deriv (deriv g) t + 2*k) t := by
    simpa using! (hg' t).hasDerivAt.add ((hasDerivAt_id' t).const_mul (2*k))
  have h1 := haux (fun t => (hd t).differentiableAt) (by
    intro t ht
    rw [(hd t).deriv]
    linarith [hcurv t ht])
  have hd₂ (t : ℝ) : HasDerivAt (fun u => g u + k * u^2) (deriv g t + k * (2 * t)) t := by
    simpa using! (hg t).hasDerivAt.add (((hasDerivAt_id' t).pow 2).const_mul k)
  have h2 := haux (fun t => (hd₂ t).differentiableAt) (by
    intro t ht
    rw [(hd₂ t).deriv]
    have := h1 t ht
    rw [h0] at this
    linarith) 1 (right_mem_Icc.mpr zero_le_one)
  norm_num at h2
  linarith

private theorem stationary_of_even {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (he : ∀ t, g (-t) = g t) : deriv g 0 = 0 := by
  have hd := (hg 0).hasDerivAt
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hd' := hd.comp_of_eq 0 hneg (neg_zero.symm)
  rw [show g ∘ (fun t => -t) = g from funext he] at hd'
  linarith [hd.unique hd']

/-- Uniform negative definiteness in a full neighborhood of the center of the facet. -/
theorem smoothF_hessian_uniform (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ p : ℝ × FacetSpace in 𝓝 0, ∀ v : FacetSpace,
      fderiv ℝ (fderiv ℝ (smoothF β p.1)) p.2 v v ≤ -4 * m * ‖v‖^2 := by
  obtain ⟨m, hm, hw⟩ := facetWeight_uniform hβ hc hn hp
  refine ⟨m, hm, ?_⟩
  filter_upwards [hw] with p h
  intro v
  rw [smoothF_hessian hβ hc]
  exact facetQuadratic_le h v

/-- The quadratic loss in the smoothed second-order term on the tangential slice. -/
theorem smoothF_quadratic_loss (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0)
    (hr : ∀ x y : X, ‖x‖ = ‖y‖ → β x = β y) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ b : FacetSpace, ‖b‖ ≤ r →
      c * ‖b‖^2 ≤ smoothF β 0 0 - smoothF β 0 b := by
  obtain ⟨m, hm, hw⟩ := facetWeight_uniform hβ hc hn hp
  have hw' : ∀ᶠ b : FacetSpace in 𝓝 0, ∀ s, m ≤ facetWeight β s 0 (signDot s b) :=
    (show Continuous (fun b : FacetSpace => ((0 : ℝ), b)) by fun_prop).continuousAt
      (x := 0) |>.eventually hw
  obtain ⟨r, hr₀, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hw'
  refine ⟨2*m, r, by positivity, hr₀, ?_⟩
  intro b hb
  let g := fun t : ℝ => smoothF β 0 (t • b)
  have hg : Differentiable ℝ g := by
    intro t
    simpa only [zero_add] using (hasDerivAt_smoothF_line hβ hc 0 0 b t).differentiableAt
  have hd (t : ℝ) : HasDerivAt (deriv g)
      (facetQuadratic (fun s => facetWeight β s 0 (signDot s (t • b))) b) t := by
    simpa only [zero_add] using hasDerivAt_deriv_smoothF_line hβ hc 0 0 b t
  have he (t : ℝ) : g (-t) = g t := by simp only [g, neg_smul, smoothF_neg hr]
  have hcurv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      deriv (deriv g) t ≤ -2 * (2*m * ‖b‖^2) := by
    have htb : t • b ∈ closedBall (0 : FacetSpace) r := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hb
    rw [(hd t).deriv, show -2 * (2*m * ‖b‖^2) = -4 * m * ‖b‖^2 by ring]
    exact facetQuadratic_le (hball htb) b
  simpa only [g, zero_smul, one_smul] using quadratic_loss hg
    (fun t => (hd t).differentiableAt) (stationary_of_even hg he) hcurv

/-- The convolution of the first-order normal term in (12). -/
def smoothDepth (β : X → ℝ) (a : ℝ) : ℝ :=
  ∫ x : X, max (a - x 0) 0 * β x

private theorem depth_integrable (hβ : Continuous β) (hc : HasCompactSupport β) (a : ℝ) :
    Integrable (fun x : X => max (a - x 0) 0 * β x) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (hc.mul_left (f := fun x : X => max (a - x 0) 0))

private theorem halfspace_integrable (hβ : Continuous β) (hc : HasCompactSupport β) (a : ℝ) :
    Integrable (fun x : X => if x 0 < a then β x else 0) :=
  (hβ.integrable_of_hasCompactSupport hc).indicator
    (show IsOpen {x : X | x 0 < a} from isOpen_lt (by fun_prop) continuous_const).measurableSet

private theorem max_shift_deriv (a r z : ℝ) (h : r ≠ a) :
    HasDerivAt (fun u => max (u - r) 0 * z) (if r < a then z else 0) a := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h]
    have hd := ((hasDerivAt_id' a).sub_const r).mul_const z
    rw [one_mul] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hu))]
  · rw [ite_eq_right (not_lt.mpr h.le)]
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hu)), zero_mul]

theorem hasDerivAt_smoothDepth (hβ : Continuous β) (hc : HasCompactSupport β) (a : ℝ) :
    HasDerivAt (smoothDepth β) (∫ x : X, if x 0 < a then β x else 0) a := by
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun u (x : X) => max (u - x 0) 0 * β x) (x₀ := a) univ_mem
    (Eventually.of_forall fun u => (depth_integrable hβ hc u).aestronglyMeasurable)
    (depth_integrable hβ hc a) (halfspace_integrable hβ hc a).aestronglyMeasurable
    ?_ (hβ.integrable_of_hasCompactSupport hc) ?_).2
  · refine Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    rw [Real.coe_nnabs, Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, mul_comm _ |β x|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (u - x 0) (v - x 0) 0
  · filter_upwards [ae_off_plane (true, true, true) 0 a] with x hx
    exact max_shift_deriv _ _ _ (by simpa using hx)

theorem smoothDepth_deriv_pos (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0) : 0 < deriv (smoothDepth β) 0 := by
  rw [(hasDerivAt_smoothDepth hβ hc 0).deriv]
  let s : FacetSigns := (true, true, true)
  apply (facetWeight_pos hβ hc hn hp s).trans_le
  unfold facetWeight
  apply integral_mono (cut_integrable hβ hc s 0 0) (halfspace_integrable hβ hc 0)
  intro x
  dsimp only
  split_ifs <;> first | exact le_rfl | exact hn x | linarith [abs_nonneg (0 - signDot s (facetTail x))]

/-- The leading normal loss saturates at the kernel scale. -/
theorem smoothDepth_loss (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℝ, 0 ≤ d →
      c * min d 1 ≤ smoothDepth β 0 - smoothDepth β (-d) := by
  have hmono : Monotone (smoothDepth β) := by
    intro a b hab
    exact integral_mono (depth_integrable hβ hc a) (depth_integrable hβ hc b)
      (fun x => mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_right hab _) le_rfl) (hn x))
  let m := deriv (smoothDepth β) 0 / 2
  have hm : 0 < m := half_pos (smoothDepth_deriv_pos hβ hc hn hp)
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_smoothDepth hβ hc 0).differentiableAt.hasDerivAt
  have hev := hlim.eventually (lt_mem_nhds (show m < deriv (smoothDepth β) 0 from
    half_lt_self (smoothDepth_deriv_pos hβ hc hn hp)))
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (eventually_nhdsWithin_iff.mp hev)
  have hsmall (d : ℝ) (hd : 0 ≤ d) (hdr : d ≤ r) :
      m * d ≤ smoothDepth β 0 - smoothDepth β (-d) := by
    rcases hd.eq_or_lt with h | h
    · simp [← h]
    have hball : -d ∈ closedBall (0 : ℝ) r := by
      simpa [Real.norm_eq_abs, abs_of_pos h] using hdr
    have hq := hb hball (show -d ∈ ({0} : Set ℝ)ᶜ from neg_ne_zero.mpr h.ne')
    simp only [zero_add, smul_eq_mul, inv_mul_eq_div, div_neg, ← neg_div, neg_sub] at hq
    exact ((lt_div_iff₀ h).mp hq).le
  refine ⟨m * min r 1, mul_pos hm (lt_min hr zero_lt_one), ?_⟩
  intro d hd
  calc
    m * min r 1 * min d 1 ≤ m * min d r := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hm.le
      exact le_min
        ((mul_le_of_le_one_left (le_min hd zero_le_one) (min_le_right _ _)).trans
          (min_le_left _ _))
        ((mul_le_of_le_one_right (le_min hr.le zero_le_one) (min_le_right _ _)).trans
          (min_le_left _ _))
    _ ≤ _ := (hsmall _ (le_min hd hr.le) (min_le_right _ _)).trans
      (sub_le_sub_left (hmono (neg_le_neg (min_le_left d r))) _)

/-- The two homogeneous terms of (12) after averaging at scale `ε`.
The integration variable is in the coordinates of the fixed kernel. -/
theorem smooth_facet_model (hβ : Continuous β) (hc : HasCompactSupport β)
    {ε : ℝ} (hε : 0 ≤ ε) (A B a : ℝ) (b : FacetSpace) :
    (∫ x : X, (A * max (ε * (a - x 0)) 0 +
      B * F (ε * (a - x 0)) (ε • (b - facetTail x))) * β x) =
      A * ε * smoothDepth β a + B * ε^2 * smoothF β a b := by
  have hF : Continuous (fun x : X => F (a - x 0) (b - facetTail x)) := by
    unfold F
    simp_rw [facetIntegral_eq]
    fun_prop
  have hi : Integrable (fun x : X => F (a - x 0) (b - facetTail x) * β x) :=
    (hF.mul hβ).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x : X => F (a - x 0) (b - facetTail x)))
  unfold smoothDepth smoothF
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((depth_integrable hβ hc a).const_mul (A*ε)) (hi.const_mul (B*ε^2))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [F_smul hε, show max (ε * (a - x 0)) 0 = ε * max (a - x 0) 0 by
    rw [mul_max_of_nonneg _ _ hε, mul_zero]]
  ring

/-- Taylor bound for the even remainder in the scaled tangential variables. -/
private theorem remainder_loss {R : FacetSpace → ℝ} {M r : ℝ} {b : FacetSpace}
    (hR : ContDiff ℝ 2 R) (he : ∀ z, R (-z) = R z)
    (hM : ∀ z, ‖z‖ ≤ r → ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ M) (hb : ‖b‖ ≤ r) :
    -(M / 2) * ‖b‖^2 ≤ R 0 - R b := by
  let g := fun t : ℝ => R (t • b)
  have hg : Differentiable ℝ g :=
    (hR.differentiable (by norm_num)).comp (show Differentiable ℝ (fun t : ℝ => t • b) by
      fun_prop)
  have hd (t : ℝ) : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ R) (t • b) b b) t := by
    simpa only [zero_add] using hessian_line hR 0 b t
  have h0 := stationary_of_even hg (fun t => by simp only [g, neg_smul, he])
  have hcurv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      deriv (deriv g) t ≤ -2 * (-(M / 2) * ‖b‖^2) := by
    have htb : ‖t • b‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hb
    let D := fderiv ℝ (fderiv ℝ R) (t • b)
    have hDb : ‖D b‖ ≤ M * ‖b‖ :=
      (D.le_opNorm b).trans (mul_le_mul_of_nonneg_right (hM _ htb) (norm_nonneg _))
    rw [(hd t).deriv, show -2 * (-(M / 2) * ‖b‖^2) = M * ‖b‖ * ‖b‖ by ring]
    exact (le_abs_self (D b b)).trans (((D b).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right hDb (norm_nonneg _)))
  simpa only [g, zero_smul, one_smul] using quadratic_loss hg
    (fun t => (hd t).differentiableAt) h0 hcurv

/-- Tangential part of (11), conditional on the scaled expansion of the smoothed
overlap. The constant term may depend on the smoothing scale. The loss in physical
coordinates is uniform as the scale shrinks. -/
theorem tangential_loss_of_expansion (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0)
    (hr : ∀ x y : X, ‖x‖ = ‖y‖ → β x = β y)
    {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    ∃ c r ε₀ : ℝ, 0 < c ∧ 0 < r ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (H R : FacetSpace → ℝ) (A : ℝ),
        (∀ z, ‖z‖ ≤ r → H (ε • z) = A + B * ε^2 * smoothF β 0 z + R z) →
        ContDiff ℝ 2 R → (∀ z, R (-z) = R z) →
        (∀ z, ‖z‖ ≤ r → ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ C * ε^3) →
        ∀ b, ‖b‖ ≤ r * ε → c * ‖b‖^2 ≤ H 0 - H b := by
  obtain ⟨m, r, hm, hr₀, hF⟩ := smoothF_quadratic_loss hβ hc hn hp hr
  refine ⟨B*m/2, r, B*m/(C+1), by positivity, hr₀, by positivity, ?_⟩
  intro ε hε hs H R A hex hR he hM b hb
  let z := ε⁻¹ • b
  have hz : ‖z‖ ≤ r := by
    rw [show z = ε⁻¹ • b from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
      inv_mul_eq_div]
    exact (div_le_iff₀ hε).mpr hb
  have hzb : ε • z = b := smul_inv_smul₀ hε.ne' b
  have hnorm : ‖b‖ = ε * ‖z‖ := by rw [← hzb, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hsmall : C * ε ≤ B*m := by
    linarith [(le_div_iff₀ (by positivity : 0 < C+1)).mp hs]
  have h₁ := hex 0 (by simpa using hr₀.le)
  have h₂ := hex z hz
  rw [smul_zero] at h₁
  rw [hzb] at h₂
  rw [h₁, h₂, hnorm]
  have h₃ := mul_le_mul_of_nonneg_left (hF z hz) (show 0 ≤ B * ε^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ ε^2 * ‖z‖^2 by positivity)
  linarith only [h₃, h₄, remainder_loss hR he hM hz]

/-- Normal part of (11), given monotonicity and a first derivative bound for the
scaled error, which here includes the entire second-order term. -/
theorem normal_loss_of_expansion (hβ : Continuous β) (hc : HasCompactSupport β)
    (hn : ∀ x, 0 ≤ β x) (hp : 0 < β 0)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ H R : ℝ → ℝ, AntitoneOn H (Ici 0) →
        (∀ t ∈ Icc (0 : ℝ) 1, H (ε*t) = A * ε * smoothDepth β (-t) + R t) →
        Differentiable ℝ R → (∀ t ∈ Icc (0 : ℝ) 1, deriv R t ≤ C * ε^2) →
        ∀ d, 0 ≤ d → c * min d ε ≤ H 0 - H d := by
  obtain ⟨m, hm, hdepth⟩ := smoothDepth_loss hβ hc hn hp
  refine ⟨A*m/2, (A*m/2)/(C+1), by positivity, by positivity, ?_⟩
  intro ε hε hs H R hH hex hR hbound d hd
  have hsmall : C * ε ≤ A*m/2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < C+1)).mp hs]
  have haux (t : ℝ) :
      HasDerivAt (fun u => R u - C * ε^2 * u) (deriv R t - C * ε^2) t := by
    simpa using! (hR t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (C * ε^2))
  have hdiff : Differentiable ℝ (fun u => R u - C * ε^2 * u) :=
    fun t => (haux t).differentiableAt
  have hmono : AntitoneOn (fun u => R u - C * ε^2 * u) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => by
        rw [(haux t).deriv]
        exact sub_nonpos.mpr (hbound t (interior_subset ht)))
  let t := min d ε / ε
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min hd hε.le) hε.le, (div_le_one hε).mpr (min_le_right _ _)⟩
  have ht' : ε*t = min d ε := by
    dsimp [t]
    field_simp
  have he₀ := hex 0 (left_mem_Icc.mpr zero_le_one)
  rw [mul_zero, neg_zero] at he₀
  have h₁ := hdepth t ht.1
  rw [min_eq_left ht.2] at h₁
  have h₂ := hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hA hε).le
  have h₄ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hε.le ht.1)
  have h₅ := hH (show min d ε ∈ Ici (0 : ℝ) from le_min hd hε.le) hd (min_le_left _ _)
  rw [← ht', hex t ht] at h₅
  rw [he₀, ← ht']
  linarith only [h₂, h₃, h₄, h₅]

end
end Cell
