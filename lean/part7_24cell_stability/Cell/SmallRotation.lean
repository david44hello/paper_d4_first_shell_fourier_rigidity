-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Main
public import Cell.Energy
public import Cell.Rotation

@[expose] public section
namespace Cell

/-! # Physical deviation under a small plane rotation

The chord length on the unit circle controls every displacement. On the
first shell of the checkerboard the point `(1,1,0,0)` realizes this bound
times its radius, and for small chords its nearest lattice site is unchanged.
-/

open MeasureTheory Metric Set Filter
noncomputable section

theorem planeRotationCoords_neg (θ : ℝ) (x : X) :
    planeRotationCoords (-θ) (planeRotationCoords θ x) = x := by
  ext i
  fin_cases i <;> simp [planeRotationCoords]
  · linear_combination x 0 * Real.sin_sq_add_cos_sq θ
  · linear_combination x 1 * Real.sin_sq_add_cos_sq θ

/-- Rotation by angle `θ` in the first coordinate plane, fixing its orthogonal complement. -/
def planeRotation (θ : ℝ) : Orientation where
  toFun := planeRotationCoords θ
  invFun := planeRotationCoords (-θ)
  left_inv := planeRotationCoords_neg θ
  right_inv x := by simpa only [neg_neg] using planeRotationCoords_neg (-θ) x
  map_add' x y := by
    ext i
    fin_cases i <;> simp [planeRotationCoords] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [planeRotationCoords] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fin.sum_univ_four, planeRotationCoords]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem planeRotation_apply (θ : ℝ) (x : X) :
    planeRotation θ x = WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1, x 2, x 3] := rfl

/-- The squared chord length times the squared radius in the moving plane. -/
theorem planeRotation_displacement_sq (θ : ℝ) (x : X) :
    ‖planeRotation θ x - x‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith only [h, Real.sin_sq_add_cos_sq (θ / 2)]
  simp [planeRotation_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fin.sum_univ_four]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ -
    2 * (x 0 ^ 2 + x 1 ^ 2) * hc

theorem planeRotation_displacement_le (θ : ℝ) (x : X) :
    ‖planeRotation θ x - x‖ ≤ 2 * |Real.sin (θ / 2)| * ‖x‖ := by
  have hr : x 0 ^ 2 + x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
    linarith only [sq_nonneg (x 2), sq_nonneg (x 3)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [planeRotation_displacement_sq, mul_pow, mul_pow, sq_abs]
  norm_num
  exact mul_le_mul_of_nonneg_left hr (by positivity)

/-- A checkerboard site remains nearest under a displacement of at most half a unit. -/
theorem infDist_L_eq_norm_sub {x q : X} (hq : q ∈ L) (hx : ‖x - q‖ ≤ 1 / 2) :
    infDist x L = ‖x - q‖ := by
  rw [← dist_eq_norm] at hx ⊢
  refine le_antisymm (infDist_le_dist_of_mem hq) ?_
  obtain ⟨p, hp, he⟩ := isClosed_L.exists_infDist_eq_dist ⟨q, hq⟩ x
  rw [he]
  by_cases heq : q = p
  · rw [heq]
  · linarith only [pairwise_L hq hp heq, dist_triangle q x p, dist_comm q x, hx]

/-- A single displaced site gives a lower bound on the deviation of the rotated comb. -/
theorem displacement_sq_le_dev_map_comb (O : Orientation) {q : X} (hq : q ∈ L)
    {D : ℝ} (hD : ‖q‖ ≤ D) (hsmall : ‖O q - q‖ ≤ 1 / 2) :
    ‖O q - q‖ ^ 2 ≤ dev D L ((comb L).map O) := by
  let := (lattice_pair.oriented O).tbγ.locallyFinite
  have hi : IntegrableOn (fun z => infDist z L ^ 2) (closedBall (0 : X) D) ((comb L).map O) :=
    ((continuous_infDist_pt L).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : X) D)
  have hsub : {O q} ⊆ closedBall (0 : X) D := by
    rw [singleton_subset_iff, mem_closedBall, dist_zero_right, O.norm_map]
    exact hD
  have hpre : O ⁻¹' {O q} = {q} := by
    ext x
    exact O.injective.eq_iff
  have hatom : ((comb L).map O).real {O q} = 1 := by
    rw [measureReal_def, Measure.map_apply O.continuous.measurable (measurableSet_singleton _),
      hpre, comb, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hq), Measure.count_singleton, ENNReal.toReal_one]
  have hle := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hz => hsub hz)
  rw [integral_singleton, hatom, one_smul, infDist_L_eq_norm_sub hq hsmall] at hle
  exact hle

/-- The rotated first-shell point `(1,1,0,0)` alone contributes eight times
the squared sine of the half-angle, including at the radius of that shell. -/
theorem planeRotation_dev_lower {θ D : ℝ} (hθ : |Real.sin (θ / 2)| ≤ 1 / 8)
    (hD : Real.sqrt 2 ≤ D) :
    8 * Real.sin (θ / 2) ^ 2 ≤ dev D L ((comb L).map (planeRotation θ)) := by
  let q : X := WithLp.toLp 2 ![1, 1, 0, 0]
  have hq : q ∈ L := by
    constructor
    · intro i
      fin_cases i
      · exact ⟨1, by simp [q]⟩
      · exact ⟨1, by simp [q]⟩
      · exact ⟨0, by simp [q]⟩
      · exact ⟨0, by simp [q]⟩
    · exact ⟨1, by norm_num [q, Fin.sum_univ_four]⟩
  have hn : ‖q‖ = Real.sqrt 2 := by
    norm_num [q, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have he : ‖planeRotation θ q - q‖ ^ 2 = 8 * Real.sin (θ / 2) ^ 2 := by
    rw [planeRotation_displacement_sq]
    simp [q]
    ring
  have hs : ‖planeRotation θ q - q‖ ≤ 1 / 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hθ 2
    rw [sq_abs] at hu
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    linarith only [he, hu]
  exact he.symm.le.trans (displacement_sq_le_dev_map_comb _ hq (hn.le.trans hD) hs)

/-- Bound the chord by the length of its arc. -/
theorem planeRotation_le_angle (θ : ℝ) (x : X) :
    ‖planeRotation θ x - x‖ ≤ |θ| * ‖x‖ := by
  refine (planeRotation_displacement_le θ x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h]

/-- A quadratic lower bound in the rotation angle itself, uniform in the observation radius. -/
theorem planeRotation_dev_ge_sq {θ D : ℝ} (hθ : 0 < θ) (hsmall : θ ≤ 1 / 4)
    (hD : Real.sqrt 2 ≤ D) :
    θ ^ 2 ≤ dev D L ((comb L).map (planeRotation θ)) := by
  have hu : |Real.sin (θ / 2)| ≤ 1 / 8 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_of_pos (half_pos hθ)]
    linarith only [hsmall]
  have hl : 3 * θ / 8 ≤ Real.sin (θ / 2) := by
    have hc : (θ / 2) ^ 3 ≤ θ / 2 :=
      pow_le_of_le_one (half_pos hθ).le (by linarith only [hsmall]) (by decide)
    linarith only [Real.sin_gt_sub_cube (half_pos hθ), hc, hθ]
  refine le_trans ?_ (planeRotation_dev_lower hu hD)
  linarith only [sq_nonneg θ, pow_le_pow_left₀ (by positivity) hl 2]

/-- Arbitrarily small plane rotations with a uniform physical deviation
lower bound on every closed ball reaching the first nonzero shell. -/
theorem small_rotations : ∀ b : ℝ, 0 < b → ∃ (t : ℝ) (O : Orientation),
    0 < t ∧ t < b ∧ (∀ x : X, ‖O x - x‖ ≤ 4 * t * ‖x‖) ∧
    ∀ D : ℝ, Real.sqrt 2 ≤ D → t ^ 2 ≤ dev D L ((comb L).map O) := by
  intro b hb
  let t := min (b / 2) (1 / 4)
  have ht : 0 < t := lt_min (half_pos hb) (by norm_num)
  refine ⟨t, planeRotation t, ht, (min_le_left _ _).trans_lt (half_lt_self hb), ?_,
    fun _ hD => planeRotation_dev_ge_sq ht (min_le_right _ _) hD⟩
  intro x
  refine (planeRotation_le_angle t x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  rw [abs_of_pos ht]
  linarith only [ht]

end
end Cell
