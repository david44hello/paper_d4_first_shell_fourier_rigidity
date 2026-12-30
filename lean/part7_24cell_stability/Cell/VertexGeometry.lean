-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Energy
public import Cell.Lattices
public import Cell.Symmetry

@[expose] public section
namespace Cell

/-! # Overlap near the vertices of the doubled cell

On a ball of radius `R` about a vertex, the overlap is confined to a ball
of radius `4 * R` about the half-vertex. Contracting this part of the cell
gives the cubic bound for the local Lipschitz constant.
-/

open MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section

/-- Four half-integral coordinates give an odd squared norm, since each
`n * (n + 1)` is even. Thus the second shell is integral. -/
theorem dualSecondShell_integral {p : X} (hp : p ∈ dualSecondShell) :
    ∀ i, ∃ n : ℤ, p i = n := by
  obtain ⟨hd, hn⟩ := mem_dualSecondShell.mp hp
  refine hd.resolve_right fun hhalf => ?_
  choose a ha using hhalf
  have hev (i : Fin 4) : Even (a i * (a i + 1)) := by
    rw [Int.even_mul, Int.even_add_one]
    exact em _
  have he : (∑ i, a i * (a i + 1)) + 1 = 2 := by
    have hs : ‖p‖^2 = (∑ i, (a i : ℝ) * (a i + 1)) + 1 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ha, Fin.sum_univ_four]
      ring
    exact_mod_cast hs.symm.trans hn
  rw [Fin.sum_univ_four] at he
  have he' := (((hev 0).add (hev 1)).add (hev 2)).add (hev 3)
  rw [Int.even_iff] at he'
  omega

private theorem vertex_coordinates {p : X} (hp : p ∈ dualSecondShell)
    (i : Fin 4) (hi : p i ≠ 0) : |p i| = 1 := by
  have hn : ‖p‖ < 2 := by nlinarith [(mem_dualSecondShell.mp hp).2]
  obtain ⟨n, he⟩ := dualSecondShell_integral hp i
  have hb : |n| < 2 := by
    have hc : |(n : ℝ)| < 2 := by simpa [he] using (PiLp.norm_apply_le p i).trans_lt hn
    exact_mod_cast hc
  have hz : n ≠ 0 := by rintro rfl; simp [he] at hi
  have hpos := abs_pos.mpr hz
  rw [he, ← Int.cast_abs, show |n| = 1 by omega, Int.cast_one]

/-- The second shell consists of signed coordinate permutations of `(1,1,0,0)`. -/
theorem dualSecondShell_signedPerm {p : X} (hp : p ∈ dualSecondShell) :
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool),
      Symmetry.signedPerm σ s p = WithLp.toLp 2 ![1, 1, 0, 0] := by
  have hn := (mem_dualSecondShell.mp hp).2
  have hs : ∑ i, (p i)^2 = 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using hn
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hz
    simp [hz] at hs
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ p j ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hji => by simp [hz j hji]), ← sq_abs, vertex_coordinates hp i hi] at hs
    norm_num at hs
  let τ := Equiv.swap 0 i
  have hτ : τ.symm j ≠ 0 := by
    intro he
    have h := congrArg τ he
    simp [τ] at h
    exact hji h
  let σ := (Equiv.swap 1 (τ.symm j)).trans τ
  have h₀ : σ 0 = i := by
    change τ ((Equiv.swap 1 (τ.symm j)) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hτ.symm]
    exact Equiv.swap_apply_left ..
  have h₁ : σ 1 = j := by simp [σ]
  let s := fun k => decide (0 ≤ p (σ k))
  let O := Symmetry.signedPerm σ s
  have hab (k : Fin 4) : O p k = |p (σ k)| := by
    by_cases hk : 0 ≤ p (σ k)
    · simp [O, Symmetry.signedPerm_apply, s, signValue, hk, abs_of_nonneg hk]
    · simp [O, Symmetry.signedPerm_apply, s, signValue, hk, abs_of_neg (lt_of_not_ge hk)]
  have ha : O p 0 = 1 := by rw [hab, h₀, vertex_coordinates hp i hi]
  have hb : O p 1 = 1 := by rw [hab, h₁, vertex_coordinates hp j hj]
  have he : ‖O p‖ ^ 2 = 2 := by rw [O.norm_map, hn]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
    ha, hb] at he
  have hc : O p 2 = 0 := by nlinarith [sq_nonneg (O p 3)]
  have hd : O p 3 = 0 := by nlinarith [sq_nonneg (O p 2)]
  refine ⟨σ, s, ?_⟩
  ext k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- Characterization of the second shell as a single signed permutation orbit. -/
theorem mem_dualSecondShell_iff_signedPerm {p : X} :
    p ∈ dualSecondShell ↔ ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool),
      Symmetry.signedPerm σ s p = WithLp.toLp 2 ![1, 1, 0, 0] := by
  refine ⟨dualSecondShell_signedPerm, ?_⟩
  rintro ⟨σ, s, he⟩
  rw [mem_dualSecondShell, ← (Symmetry.signedPerm_preserves σ s).mem_dual,
    ← (Symmetry.signedPerm σ s).norm_map p, he]
  constructor
  · left
    intro i
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  · norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]

/-- Each second-shell point yields a vertex of the cell after halving. -/
theorem half_vertex_mem_V {p : X} (hp : p ∈ dualSecondShell) : (1/2 : ℝ) • p ∈ V := by
  obtain ⟨σ, s, he⟩ := dualSecondShell_signedPerm hp
  rw [← (Symmetry.signedPerm_preserves σ s).mem_V, map_smul, he]
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_four]

private def standardVertex : X := WithLp.toLp 2 ![1, 1, 0, 0]

private theorem standardVertex_localization {R : ℝ} {x t : X}
    (hx : x ∈ closedBall standardVertex R) (ht : t ∈ V) (htx : t - x ∈ V) :
    t ∈ closedBall ((1/2 : ℝ) • standardVertex) (4 * R) := by
  rw [mem_closedBall, dist_eq_norm] at hx ⊢
  have bound (i : Fin 4) (hi : standardVertex i = 1) :
      1/2 - R ≤ t i ∧ |t i - 1/2| ≤ R := by
    have hx' : |x i - 1| ≤ R := by
      simpa [hi] using (PiLp.norm_apply_le (x - standardVertex) i).trans hx
    have ht' : |t i - x i| ≤ 1/2 := htx.1 i
    have hl : 1/2 - R ≤ t i := by linarith [(abs_le.mp ht').1, (abs_le.mp hx').1]
    refine ⟨hl, abs_le.mpr ⟨by linarith, ?_⟩⟩
    linarith [(abs_le.mp (ht.1 i)).2, norm_nonneg (x - standardVertex)]
  obtain ⟨ha, ha'⟩ := bound 0 rfl
  obtain ⟨hb, hb'⟩ := bound 1 rfl
  have hs := ht.2
  rw [Fin.sum_univ_four] at hs
  refine (Ridge.norm_le_sum_abs _).trans ?_
  norm_num [Fin.sum_univ_four, standardVertex]
  linarith only [ha, hb, ha', hb', hs, le_abs_self (t 0), le_abs_self (t 1)]

/-- Localization of the entire overlap near the corresponding vertex of `V`. -/
theorem vertex_localization {p x : X} {R : ℝ} (hp : p ∈ dualSecondShell)
    (hx : x ∈ closedBall p R) :
    {t | t ∈ V ∧ t - x ∈ V} ⊆ closedBall ((1/2 : ℝ) • p) (4 * R) := by
  obtain ⟨σ, s, he⟩ := dualSecondShell_signedPerm hp
  let O := Symmetry.signedPerm σ s
  have hO : Symmetry.Preserves O := Symmetry.signedPerm_preserves σ s
  have hq : O p = standardVertex := he
  have hx' : O x ∈ closedBall standardVertex R := by
    rw [mem_closedBall, ← hq, O.isometry.dist_eq]
    exact hx
  rintro t ⟨ht, htx⟩
  rw [mem_closedBall, ← O.isometry.dist_eq t, map_smul, hq]
  exact standardVertex_localization hx' ((hO.mem_V _).mpr ht)
    (by rw [← map_sub, hO.mem_V]; exact htx)

/-- For c in V and 0 < R ≤ 1/4, shifting at most 4R toward zero leaves room in V for a
closed ball of radius 2R. -/
private theorem exists_contraction_center {c : X} (hc : c ∈ V) {R : ℝ}
    (hR : 0 < R) (hsmall : R ≤ 1/4) :
    ∃ w ∈ V ∩ closedBall c (4 * R), closedBall w (2 * R) ⊆ V := by
  let w := (1 - 4 * R) • c
  have hb : closedBall w (2 * R) ⊆ V := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    refine mem_V_iff_inner_le.mpr fun u hu => ?_
    have hi := (le_abs_self _).trans (abs_real_inner_le_norm (t - w) u)
    rw [inner_sub_left, hu.2, mul_one] at hi
    have hw : ⟪w, u⟫ ≤ (1 - 4 * R) * (1/2) := by
      unfold w
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (mem_V_iff_inner_le.mp hc u hu) (by linarith)
    linarith
  refine ⟨w, ⟨hb (mem_closedBall_self (by positivity)), ?_⟩, hb⟩
  have hnorm : ‖c‖ ≤ 1 := (Ridge.norm_le_sum_abs _).trans hc.2
  rw [mem_closedBall, dist_eq_norm, show w - c = -(4 * R) • c by unfold w; module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 4 * R)]
  exact mul_le_of_le_one_right (by positivity) hnorm

/-- A contraction of `W` about `w` stays in `W` and remains in the cell
after translation by `z`. Its volume bounds the part that survives. -/
private theorem contraction_volume {W : Set X} (hW : W ⊆ V) (hc : Convex ℝ W)
    {w z : X} (hw : w ∈ W) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hz : w + r⁻¹ • z ∈ V) :
    (1 - r)^4 * volume.real W ≤ volume.real (W ∩ (fun t => t + z) ⁻¹' V) := by
  let T := W ∩ (fun t => t + z) ⁻¹' V
  let S := (fun t => t + r • w) ⁻¹' T
  have hsub : (1 - r) • W ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hc ht hw (sub_nonneg.mpr hr') hr.le (sub_add_cancel _ _), ?_⟩
    change (1 - r) • t + r • w + z ∈ V
    simpa only [smul_add, smul_inv_smul₀ hr.ne', add_assoc] using
      convex_V (hW ht) hz (sub_nonneg.mpr hr') hr.le (sub_add_cancel _ _)
  have he : volume S = volume T := measure_preimage_add_right volume _ _
  have hf : volume S < ⊤ := he.trans_lt
    (measure_lt_top_mono (inter_subset_left.trans hW) isCompact_V.measure_lt_top)
  have hv := measureReal_mono (μ := volume) hsub hf.ne
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr hr'),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    measureReal_def, he] at hv
  exact hv

/-- Only points of the localized set that leave `V` under the shift
`y - x` can contribute to a decrease in overlap. -/
private theorem overlap_loss {W : Set X} (hW : W ⊆ V) (hm : MeasurableSet W)
    {x y : X} (hx : {t | t ∈ V ∧ t - x ∈ V} ⊆ W) :
    h x - h y ≤ (volume.real W - volume.real (W ∩ (fun t => t + (y - x)) ⁻¹' V)) / rho := by
  let A (a : X) := {t | t ∈ V ∧ t - a ∈ V}
  let T := W ∩ (fun t => t + (y - x)) ⁻¹' V
  let B := (fun t => t + (y - x)) ⁻¹' A y
  have hsub : A x ⊆ B ∪ (W \ T) := by
    intro t ht
    by_cases hy : t + (y - x) ∈ V
    · exact Or.inl ⟨hy, by rw [show t + (y - x) - y = t - x by abel]; exact ht.2⟩
    · exact Or.inr ⟨hx ht, fun hn => hy hn.2⟩
  have he : volume B = volume (A y) := measure_preimage_add_right volume _ _
  have hf : volume W < ⊤ := measure_lt_top_mono hW isCompact_V.measure_lt_top
  have hb : volume B < ⊤ := he.trans_lt
    (measure_lt_top_mono (fun _ ht => ht.1) isCompact_V.measure_lt_top)
  have ht : MeasurableSet T := hm.inter (measurableSet_V.preimage (by fun_prop))
  have hle := (measureReal_mono (μ := volume) hsub (measure_union_lt_top hb
    (measure_lt_top_mono sdiff_subset hf)).ne).trans (measureReal_union_le _ _)
  have he' : volume.real B = volume.real (A y) := congrArg ENNReal.toReal he
  rw [he', measureReal_sdiff inter_subset_left ht hf.ne] at hle
  change volume.real (A x) / rho - volume.real (A y) / rho ≤
    (volume.real W - volume.real T) / rho
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [hle]) (by norm_num [rho])

private theorem volume_localization_ball (c : X) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall c (4 * R)) = vol 4 * R^4 := by
  rw [vol, Measure.addHaar_real_closedBall _ _ (by positivity : 0 ≤ 4 * R),
    Measure.addHaar_real_closedBall _ _ (by norm_num : (0 : ℝ) ≤ 4), finrank_euclideanSpace_fin]
  ring

/-- The normalized overlap vanishes to fourth order at every second-shell point. -/
theorem vertex_h_le {p x : X} (hp : p ∈ dualSecondShell) {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ closedBall p R) : h x ≤ 2 * vol 4 * R^4 := by
  have hv := measureReal_mono (μ := volume) (vertex_localization hp hx)
    measure_closedBall_lt_top.ne
  rw [volume_localization_ball _ hR] at hv
  unfold h rho
  linarith only [hv]

private theorem vertex_h_sub_le {p x y : X} (hp : p ∈ dualSecondShell) {R : ℝ}
    (hR : 0 < R) (hsmall : R ≤ 1/4) (hx : x ∈ closedBall p R) (hy : y ∈ closedBall p R) :
    h x - h y ≤ 4 * vol 4 * R^3 * ‖x - y‖ := by
  by_cases he : y = x
  · simp [he]
  let W := V ∩ closedBall ((1/2 : ℝ) • p) (4 * R)
  have hW : W ⊆ V := inter_subset_left
  have hc : Convex ℝ W := convex_V.inter (convex_closedBall _ _)
  have hm : MeasurableSet W := measurableSet_V.inter measurableSet_closedBall
  have hloc : {t | t ∈ V ∧ t - x ∈ V} ⊆ W :=
    fun t ht => ⟨ht.1, vertex_localization hp hx ht⟩
  have hvol : volume.real W ≤ vol 4 * R^4 := by
    rw [← volume_localization_ball ((1/2 : ℝ) • p) hR.le]
    exact measureReal_mono inter_subset_right measure_closedBall_lt_top.ne
  obtain ⟨w, hw, hb⟩ := exists_contraction_center (half_vertex_mem_V hp) hR hsmall
  let r := ‖y - x‖ / (2 * R)
  have hr : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (by positivity)
  have hr' : r ≤ 1 := by
    rw [mem_closedBall] at hx hy
    unfold r
    rw [div_le_iff₀ (by positivity), ← dist_eq_norm]
    linarith only [hx, hy, dist_triangle_right y x p]
  have hz : w + r⁻¹ • (y - x) ∈ V := by
    apply hb
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    exact (div_mul_cancel₀ _ (by positivity : 2 * R ≠ 0)).symm.le
  have hsurv := contraction_volume hW hc hw hr hr' hz
  have hcoef : 1 - (1 - r)^4 ≤ 4 * r := by
    nlinarith only [show 0 ≤ r^2 * ((r - 2)^2 + 2) by positivity]
  refine (overlap_loss (y := y) hW hm hloc).trans ?_
  calc
    _ ≤ (4 * r * volume.real W) / rho := by
      apply div_le_div_of_nonneg_right _ (by norm_num [rho])
      linarith only [hsurv, mul_le_mul_of_nonneg_right hcoef
        (measureReal_nonneg : 0 ≤ volume.real W)]
    _ ≤ (4 * r * (vol 4 * R^4)) / rho :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by positivity))
        (by norm_num [rho])
    _ = _ := by
      rw [norm_sub_rev x y]
      unfold r rho
      field_simp

/-- A uniform cubic bound for the Lipschitz constant on a vertex ball. -/
theorem vertex_h_lipschitz {p x y : X} (hp : p ∈ dualSecondShell) {R : ℝ}
    (hR : 0 < R) (hsmall : R ≤ 1/4) (hx : x ∈ closedBall p R) (hy : y ∈ closedBall p R) :
    |h x - h y| ≤ 4 * vol 4 * R^3 * ‖x - y‖ := by
  refine abs_sub_le_iff.mpr ⟨vertex_h_sub_le hp hR hsmall hx hy, ?_⟩
  rw [norm_sub_rev]
  exact vertex_h_sub_le hp hR hsmall hy hx

/-- Uniform size and variation of the overlap near the vertices of the doubled cell. -/
theorem vertex_h : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ dualSecondShell, ∀ R : ℝ, 0 < R → R ≤ 3/100 →
    ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R,
      h x ≤ C * R^4 ∧ |h x - h y| ≤ C * R^3 * ‖x - y‖ := by
  have hv : 0 < vol 4 := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : X) (by norm_num : (0 : ℝ) < 4)).ne'
    measure_closedBall_lt_top.ne
  refine ⟨4 * vol 4, by positivity, ?_⟩
  intro p hp R hR hs x hx y hy
  refine ⟨(vertex_h_le hp hR.le hx).trans ?_, vertex_h_lipschitz hp hR (by linarith) hx hy⟩
  gcongr
  norm_num

end
end Cell
