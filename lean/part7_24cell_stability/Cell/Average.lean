-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Symmetry
public import Cell.Energy
public import Cell.PhaseKernel
public import Cell.Absorption

@[expose] public section
namespace Cell
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace FourierTransform ENNReal ContDiff
noncomputable section

/-!
# Finite averaging of Fourier pairs

We average both measures over the orthogonal stabilizer of the unit normals.
The same average preserves the excess, the loss at every radius and the
total phase cost for every radial integrable weight. A radial phase kernel
comes from a rescaled autocorrelation. For an invariant reciprocal measure,
the first moments at all dual vectors follow from the mixed difference
estimate and transitivity on the unit normals.
-/

namespace Symmetry

variable {μ γ ν : Measure X}

/-- Invariance of a measure under the full symmetry group of the cell. -/
def Invariant (μ : Measure X) : Prop :=
  ∀ O : Orientation, Preserves O → μ.map O = μ

/-- Uniform average of the pushforwards of a measure. -/
def average (μ : Measure X) : Measure X :=
  (Fintype.card stabilizer : ℝ≥0∞)⁻¹ • ∑ O : stabilizer, μ.map O.val

private theorem card_ne_zero : (Fintype.card stabilizer : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem average_apply (μ : Measure X) (s : Set X) :
    average μ s = (Fintype.card stabilizer : ℝ≥0∞)⁻¹ *
      ∑ O : stabilizer, μ (O.val ⁻¹' s) := by
  rw [average, smul_apply, smul_eq_mul, sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun O _ => (orientation_embedding O.val).map_apply μ s

private theorem average_const (a : ℝ≥0∞) :
    (Fintype.card stabilizer : ℝ≥0∞)⁻¹ * (∑ _ : stabilizer, a) = a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel card_ne_zero (ENNReal.natCast_ne_top _), one_mul]

theorem invariant_average (μ : Measure X) : Invariant (average μ) := by
  intro O hO
  let g : stabilizer := ⟨O, hO⟩
  ext s
  rw [(orientation_embedding O).map_apply, average_apply, average_apply]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulLeft g)
    (fun P : stabilizer => μ (P.val ⁻¹' s)))

theorem average_tb (hμ : TB μ) : TB (average μ) := by
  obtain ⟨M, hM, hb⟩ := hμ
  refine ⟨M, hM, fun a => ?_⟩
  rw [average_apply]
  refine le_trans ?_ (average_const M).le
  exact mul_le_mul_right (Finset.sum_le_sum fun O _ => by
    rw [O.val.preimage_closedBall]
    exact hb _) _

theorem average_origin (hμ : Measure.dirac 0 ≤ μ) : Measure.dirac 0 ≤ average μ := by
  intro s
  rw [average_apply]
  refine le_trans (average_const _).symm.le ?_
  apply mul_le_mul_right
  refine Finset.sum_le_sum fun O _ => ?_
  have hm : Measure.dirac (0 : X) ≤ μ.map O.val := by
    simpa using Measure.map_mono hμ O.val.continuous.measurable
  rw [← (orientation_embedding O.val).map_apply]
  exact hm s

theorem integral_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} (hf : ∀ O : stabilizer, Integrable f (μ.map O.val)) :
    (∫ x, f x ∂average μ) =
      (Fintype.card stabilizer : ℝ)⁻¹ • ∑ O : stabilizer, ∫ x, f x ∂μ.map O.val := by
  rw [average, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun O _ => hf O)]

private theorem mean_const (a : ℝ) :
    (Fintype.card stabilizer : ℝ)⁻¹ * (∑ _ : stabilizer, a) = a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := stabilizer))), one_mul]

theorem average_pair (H : Pair γ ν) : Pair (average γ) (average ν) := by
  refine ⟨average_tb H.tbγ, average_tb H.tbν, ?_,
    average_origin H.originγ, average_origin H.originν⟩
  intro f
  rw [integral_average (fun O => (H.oriented O.val).tbγ.integrable_schwartz (𝓕 f)),
    integral_average (fun O => (H.oriented O.val).tbν.integrable_schwartz f)]
  simp_rw [fun O : stabilizer => (H.oriented O.val).fourier f]
  rw [← Finset.mul_sum, Complex.real_smul, Complex.real_smul, mul_left_comm]

theorem E_average (H : Pair γ ν) : E (average ν) = E ν := by
  have hint {σ : Measure X} (hb : TB σ) : Integrable h σ := by
    let := hb.locallyFinite
    exact continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  apply add_right_cancel (b := h 0)
  rw [excess_add (average_origin H.originν) (hint (average_tb H.tbν)),
    integral_average (fun O => hint (H.oriented O.val).tbν), smul_eq_mul]
  have he (O : stabilizer) : (∫ x, h x ∂ν.map O.val) = E ν + h 0 := by
    rw [← excess_add (H.oriented O.val).originν (hint (H.oriented O.val).tbν),
      (mem_stabilizer_iff.mp O.property).E_map H.originν]
  simp_rw [he]
  exact mean_const _

theorem totalPhaseCost_average {W : X → ℝ} (hi : Integrable W γ)
    (hr : ∀ x y : X, ‖x‖ = ‖y‖ → W x = W y) :
    totalPhaseCost (average γ) W = totalPhaseCost γ W := by
  have hO (O : stabilizer) : Integrable W (γ.map O.val) := by
    rw [(orientation_embedding O.val).integrable_map_iff]
    simpa only [Function.comp_def, fun x => hr _ _ (O.val.norm_map x)] using hi
  have ha : Integrable W (average γ) :=
    (integrable_finsetSum_measure.mpr (fun O _ => hO O)).smul_measure
      (ENNReal.inv_ne_top.mpr card_ne_zero)
  rw [totalPhaseCost_eq_integral ha,
    integral_average (fun O => integrable_unitDeficit_mul (hO O)), smul_eq_mul]
  have he (O : stabilizer) :
      (∫ z, unitDeficit z * W z ∂γ.map O.val) = totalPhaseCost γ W := by
    rw [← totalPhaseCost_eq_integral (hO O)]
    exact (mem_stabilizer_iff.mp O.property).totalPhaseCost_radial γ hr
  simp_rw [he]
  exact mean_const _

theorem origin_average (μ : Measure X) : (average μ).real {0} = μ.real {0} := by
  have he (O : stabilizer) : O.val ⁻¹' ({0} : Set X) = {0} := by ext x; simp
  simp only [measureReal_def, average_apply, he, average_const]

private theorem dev_average (D : ℝ) (S : Set X) (hb : ∀ O : stabilizer, TB (μ.map O.val)) :
    dev D S (average μ) = (Fintype.card stabilizer : ℝ)⁻¹ *
      ∑ O : stabilizer, dev D S (μ.map O.val) := by
  have hi (O : stabilizer) : Integrable ((closedBall (0 : X) D).indicator
      (fun x => infDist x S ^ 2)) (μ.map O.val) := by
    let := (hb O).locallyFinite
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (((continuous_infDist_pt S).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))
  simpa only [dev, integral_indicator measurableSet_closedBall, smul_eq_mul]
    using integral_average hi

theorem loss_average (H : Pair γ ν) (D : ℝ) :
    loss D (average γ) (average ν) = loss D γ ν := by
  have he (O : stabilizer) : dev D L (γ.map O.val) + dev D dual (ν.map O.val) =
      dev D L γ + dev D dual ν := by
    have h := (mem_stabilizer_iff.mp O.property).loss_map D γ ν
    rw [loss, loss, origin_map, origin_map, add_assoc, add_assoc] at h
    exact add_left_cancel h
  rw [loss, origin_average, origin_average,
    dev_average D L (fun O => (H.oriented O.val).tbγ),
    dev_average D dual (fun O => (H.oriented O.val).tbν),
    add_assoc (_ - 2), ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [he]
  rw [mean_const, loss, add_assoc (_ - 2)]

end Symmetry

open Symmetry

/-- A single pair works for every observation radius and every radial weight. -/
theorem Pair.exists_symmetric {γ ν : Measure X} (H : Pair γ ν) :
    ∃ γ' ν' : Measure X, Pair γ' ν' ∧ Invariant γ' ∧ Invariant ν' ∧ E ν' = E ν ∧
      (∀ D, loss D γ' ν' = loss D γ ν) ∧
      ∀ W : X → ℝ, Integrable W γ → (∀ x y : X, ‖x‖ = ‖y‖ → W x = W y) →
        totalPhaseCost γ' W = totalPhaseCost γ W :=
  ⟨_, _, average_pair H, invariant_average γ, invariant_average ν, E_average H,
    loss_average H, fun _ => totalPhaseCost_average⟩

/-- The best admissible constant at each radius is unchanged by the
restriction to invariant pairs. -/
theorem stability_iff_symmetric :
    Stability ↔ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ γ ν : Measure X,
      Pair γ ν → Invariant γ → Invariant ν → loss D γ ν ≤ C * E ν := by
  constructor
  · intro h D hD
    obtain ⟨C, hC, hb⟩ := h D hD
    exact ⟨C, hC, fun γ ν H _ _ => hb γ ν H⟩
  · intro h D hD
    obtain ⟨C, hC, hb⟩ := h D hD
    refine ⟨C, hC, fun γ ν H => ?_⟩
    rw [← loss_average H D, ← E_average H]
    exact hb _ _ (average_pair H) (invariant_average γ) (invariant_average ν)

/-! ## A radial phase kernel -/

/-- Rescale the radial autocorrelation used to smooth the overlap to
radius `1/8`, then normalize its value at zero. -/
theorem exists_radial_phaseBump :
    ∃ b : PhaseBump, ∀ x y : X, ‖x‖ = ‖y‖ → b.test x = b.test y := by
  let f := dilateKernel overlapKernel (1 / 8)
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hd : ContDiff ℝ ∞ f := contDiff_dilateKernel contDiff_overlapKernel _
  have hs : HasCompactSupport f :=
    hasCompactSupport_dilateKernel hasCompactSupport_overlapKernel hε
  have h₀ : 0 < f 0 := by
    simp only [f, dilateKernel, smul_zero]
    exact mul_pos (by positivity) overlapKernel_pos_zero
  let g : SchwartzMap X ℂ :=
    (hs.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hd)
  let t := (((f 0)⁻¹ : ℝ) : ℂ) • g
  have ht (x : X) : t x = (((f 0)⁻¹ * f x : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    rfl
  have hF (z : X) : 𝓕 g z = (overlapMultiplier ((1 / 8 : ℝ) • z) : ℂ) := by
    rw [SchwartzMap.fourier_coe]
    exact (fourier_dilateKernel overlapKernel hε z).trans (fourier_overlapKernel _)
  refine ⟨⟨t, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [ht, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (inv_nonneg.mpr h₀.le)
      (mul_nonneg (by positivity) (overlapKernel_nonneg _))
  · intro z
    unfold t
    rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, hF,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (inv_nonneg.mpr h₀.le) (overlapMultiplier_nonneg _)
  · rw [ht, inv_mul_cancel₀ h₀.ne', Complex.ofReal_one]
  · intro x hx
    have hz : overlapKernel ((1 / 8 : ℝ)⁻¹ • x) = 0 := by
      by_contra hn
      have h := support_overlapKernel hn
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs] at h
      norm_num at h
      linarith
    simp only [ht, f, dilateKernel, hz, mul_zero, Complex.ofReal_zero]
  · intro x y hxy
    have he : f x = f y := by
      unfold f dilateKernel
      rw [overlapKernel_radial _ ((1 / 8 : ℝ)⁻¹ • y) (by rw [norm_smul, norm_smul, hxy])]
    change t x = t y
    rw [ht, ht, he]

theorem PhaseBump.kernel_radial (b : PhaseBump)
    (hb : ∀ x y : X, ‖x‖ = ‖y‖ → b.test x = b.test y)
    (x y : X) (hxy : ‖x‖ = ‖y‖) : b.kernel x = b.kernel y := by
  apply tsum_congr
  intro j
  rw [term, term, dilate_apply, dilate_apply,
    hb _ ((2 : ℝ) ^ j • y) (by rw [norm_smul, norm_smul, hxy])]

/-- Fourier transformation preserves radiality by orthogonal change of variables. -/
theorem IsPhaseKernel.weight_radial {Φ W : X → ℝ} (K : IsPhaseKernel Φ W)
    (hr : ∀ x y : X, ‖x‖ = ‖y‖ → Φ x = Φ y) (x y : X) (hxy : ‖x‖ = ‖y‖) :
    W x = W y := by
  let O : Orientation := (Submodule.span ℝ ({x - y} : Set X))ᗮ.reflection
  have hO : O x = y := Submodule.reflection_sub hxy
  apply Complex.ofReal_injective
  rw [← K.fourier, ← K.fourier, ← hO, Real.fourier_eq, Real.fourier_eq,
    ← O.measurePreserving.integral_comp (orientation_embedding O)
      (fun z => Real.fourierChar (-⟪z, O x⟫) • (Φ z : ℂ))]
  simp only [O.inner_map_map, fun z => hr _ _ (O.norm_map z)]

/-- Both tests in the phase identity (4) can be fixed radially, independently
of the pair. -/
theorem exists_radial_phaseKernel :
    ∃ Φ W : X → ℝ, IsPhaseKernel Φ W ∧
      (∀ x y : X, ‖x‖ = ‖y‖ → Φ x = Φ y) ∧ (∀ x y : X, ‖x‖ = ‖y‖ → W x = W y) := by
  obtain ⟨b, hb⟩ := exists_radial_phaseBump
  exact ⟨_, _, b.isPhaseKernel, b.kernel_radial hb, b.isPhaseKernel.weight_radial (b.kernel_radial hb)⟩

/-! ## First moments of a symmetric reciprocal measure -/

namespace Symmetry

variable {χ : X → ℝ} {ν : Measure X}

/-- The displacement integral, written using the same density as `Absorption.cut`. -/
def firstMoment (χ : X → ℝ) (ν : Measure X) (p : X) : X :=
  Absorption.w p (ν.withDensity fun x => ENNReal.ofReal (χ (x - p)))

/-- The common slope on the unit normals, read off at the first coordinate axis. -/
def unitSlope (χ : X → ℝ) (ν : Measure X) : ℝ := firstMoment χ ν Ridge.v 0

theorem firstMoment_unit (hi : Invariant ν) (hm : Measurable χ)
    (hr : ∀ x y : X, ‖x‖ = ‖y‖ → χ x = χ y) {u : X} (hu : u ∈ U) :
    firstMoment χ ν u = unitSlope χ ν • u := by
  obtain ⟨a, ha⟩ := first_moment_units hi hm hr
  have he : unitSlope χ ν = a := by
    change (∫ x, x - Ridge.v ∂ν.withDensity
      (fun x => ENNReal.ofReal (χ (x - Ridge.v)))) 0 = a
    rw [ha _ Ridge.v_mem_U, PiLp.smul_apply, v_apply]
    simp
  rw [he]
  exact ha _ hu

theorem firstMoment_eq_integral (hm : Measurable χ) (hn : ∀ x, 0 ≤ χ x) (p : X) :
    firstMoment χ ν p = ∫ x, χ (x - p) • (x - p) ∂ν := by
  have hm' : Measurable (fun x : X => χ (x - p)) :=
    hm.comp (measurable_id.sub measurable_const)
  rw [firstMoment, Absorption.w, integral_withDensity_eq_integral_toReal_smul
    hm'.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

theorem firstMoment_neg (hi : Invariant ν) (hm : Measurable χ) (hn : ∀ x, 0 ≤ χ x)
    (he : Function.Even χ) (p : X) : firstMoment χ ν (-p) = -firstMoment χ ν p := by
  let O : Orientation := LinearIsometryEquiv.neg ℝ
  have hO : Preserves O := by
    apply preserves_of_mapsTo
    intro x hx
    change -x ∈ U
    exact ⟨by simpa using sub_mem_dual zero_mem_dual hx.1, by rw [norm_neg, hx.2]⟩
  rw [firstMoment_eq_integral hm hn, firstMoment_eq_integral hm hn]
  conv_lhs => rw [← hi O hO, (orientation_embedding O).integral_map]
  change (∫ x, χ (-x - -p) • (-x - -p) ∂ν) = _
  simp_rw [show ∀ x : X, -x - -p = -(x - p) by intro x; abel, he _, smul_neg]
  rw [integral_neg]

theorem firstMoment_zero (hi : Invariant ν) (hm : Measurable χ) (hn : ∀ x, 0 ≤ χ x)
    (he : Function.Even χ) : firstMoment χ ν 0 = 0 := by
  have h := firstMoment_neg hi hm hn he 0
  rw [neg_zero] at h
  ext i
  exact neg_eq_self.mp (congrArg (fun x : X => x i) h.symm)

/-- Each coordinate is a translate of one fixed Schwartz test. -/
private theorem firstMoment_coordinate (hd : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (i : Fin 4) :
    ∃ f : SchwartzMap X ℂ, ∀ {ν : Measure X}, TB ν → ∀ p : X,
      shiftIntegral ν f p = (firstMoment χ ν p i : ℂ) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  let g : X → X := fun x => χ x • x
  have hg : ContDiff ℝ ∞ g := hd.smul contDiff_id
  have hc : HasCompactSupport g := hs.smul_right (f' := id)
  let A := Complex.ofRealCLM.comp L
  let f : SchwartzMap X ℂ :=
    (hc.comp_left (g := A) (map_zero A)).toSchwartzMap (A.contDiff.comp hg)
  refine ⟨f, ?_⟩
  intro ν ht p
  let := ht.locallyFinite
  have hint : Integrable (fun x => g (x - p)) ν :=
    (hg.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.subRight p))
  rw [firstMoment_eq_integral hd.continuous.measurable hn]
  exact A.integral_comp_comm hint

/-- The mixed difference estimate (5) for the vector displacement integral.
The constant is uniform in the pair and in the choice of dominating weight. -/
theorem firstMoment_secondDifference (hd : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) {p q : X} (hp : p ∈ dual) (hq : q ∈ dual)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      ‖firstMoment χ ν (p + q) - firstMoment χ ν p - firstMoment χ ν q + firstMoment χ ν 0‖ ≤
        C * totalPhaseCost γ W := by
  choose f hf using firstMoment_coordinate hd hs hn
  choose C hC hb using fun i => secondDifference_le_total (f i) hp hq hc
  refine ⟨∑ i, C i, Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty, ?_⟩
  intro γ ν H W hW hlow
  refine (Ridge.norm_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hb i H hW hlow
  simp only [hf i H.tbν, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-- Equation (6) for every fixed dual vector. The unit vectors generate
the dual lattice. Oddness handles inverses and (5) handles addition. -/
theorem firstMoment_dual (hd : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hr : ∀ x y : X, ‖x‖ = ‖y‖ → χ x = χ y)
    {c : ℝ} (hc : 0 < c) {p : X} (hp : p ∈ dual) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ ν : Measure X}, Pair γ ν → Invariant ν →
      ∀ {W : X → ℝ}, Integrable W γ → (∀ z, c * phaseWeight z ≤ W z) →
      ‖firstMoment χ ν p - unitSlope χ ν • p‖ ≤ C * totalPhaseCost γ W := by
  have hm := hd.continuous.measurable
  have he : Function.Even χ := fun x => hr _ _ (norm_neg x)
  let G : AddSubgroup X := {
    carrier := {a | a ∈ dual ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ ν : Measure X}, Pair γ ν → Invariant ν →
      ∀ {W : X → ℝ}, Integrable W γ → (∀ z, c * phaseWeight z ≤ W z) →
      ‖firstMoment χ ν a - unitSlope χ ν • a‖ ≤ C * totalPhaseCost γ W}
    zero_mem' := by
      refine ⟨zero_mem_dual, 0, le_rfl, ?_⟩
      intro γ ν H hi W hW hlow
      simp [firstMoment_zero hi hm hn he]
    neg_mem' := by
      rintro a ⟨ha, A, hA, h⟩
      refine ⟨by simpa using sub_mem_dual zero_mem_dual ha, A, hA, ?_⟩
      intro γ ν H hi W hW hlow
      rw [firstMoment_neg hi hm hn he, smul_neg, neg_sub_neg, norm_sub_rev]
      exact h H hi hW hlow
    add_mem' := by
      rintro a b ⟨ha, A, hA, ha'⟩ ⟨hb, B, hB, hb'⟩
      obtain ⟨D, hD, h⟩ := firstMoment_secondDifference hd hs hn ha hb hc
      refine ⟨add_mem_dual ha hb, D + A + B, by positivity, ?_⟩
      intro γ ν H hi W hW hlow
      have hΔ := h H hW hlow
      rw [firstMoment_zero hi hm hn he, add_zero] at hΔ
      have hsum := add_le_add (add_le_add hΔ (ha' H hi hW hlow)) (hb' H hi hW hlow)
      rw [add_mul, add_mul]
      refine le_trans ?_ hsum
      rw [show firstMoment χ ν (a + b) - unitSlope χ ν • (a + b) =
        (firstMoment χ ν (a + b) - firstMoment χ ν a - firstMoment χ ν b) +
          (firstMoment χ ν a - unitSlope χ ν • a) +
          (firstMoment χ ν b - unitSlope χ ν • b) by rw [smul_add]; abel]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _) }
  have hG : U ⊆ G := by
    intro u hu
    refine ⟨hu.1, 0, le_rfl, ?_⟩
    intro γ ν H hi W hW hlow
    simp [firstMoment_unit hi hm hr hu]
  exact (dual_subset_of_unitDirections G hG hp).2

/-- A common constant for the entire second shell, fixed before the pair. -/
theorem firstMoment_vertices (hd : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hr : ∀ x y : X, ‖x‖ = ‖y‖ → χ x = χ y)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → Invariant ν →
      ∀ {W : X → ℝ}, Integrable W γ → (∀ z, c * phaseWeight z ≤ W z) →
      ∀ p ∈ dualSecondShell,
        ‖firstMoment χ ν p - unitSlope χ ν • p‖ ≤ C * totalPhaseCost γ W := by
  choose A hA ha using fun p : dualSecondShell =>
    firstMoment_dual hd hs hn hr hc (mem_dualSecondShell.mp p.property).1
  have hsum : 0 ≤ ∑ p, A p := Finset.sum_nonneg fun p _ => hA p
  refine ⟨1 + ∑ p, A p, by positivity, ?_⟩
  intro γ ν H hi W hW hlow p hp
  have ht : 0 ≤ totalPhaseCost γ W :=
    totalPhaseCost_nonneg fun z => (mul_pos hc (phaseWeight_pos z)).le.trans (hlow z)
  refine (ha ⟨p, hp⟩ H hi hW hlow).trans (mul_le_mul_of_nonneg_right ?_ ht)
  exact (Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_univ _)).trans
    (le_add_of_nonneg_left zero_le_one)

end Symmetry

/-- The two first-moment estimates of (6) for one fixed phase kernel.
The constant is chosen before the pair and the same scalar works on both shells. -/
theorem IsPhaseKernel.firstEstimate {Φ W χ : X → ℝ} (k : IsPhaseKernel Φ W)
    (hd : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hr : ∀ x y : X, ‖x‖ = ‖y‖ → χ x = χ y) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ν : Measure X, Pair γ ν → Invariant ν →
      ∃ l : ℝ, (∀ u ∈ U, firstMoment χ ν u = l • u) ∧
        ∀ p ∈ dualSecondShell, ‖firstMoment χ ν p - l • p‖ ≤ C * totalPhaseCost γ W := by
  obtain ⟨c, hc, hl⟩ := k.lower
  obtain ⟨C, hC, h⟩ := firstMoment_vertices hd hs hn hr hc
  exact ⟨C, hC, fun _ ν H hi => ⟨unitSlope χ ν,
    fun _ hu => firstMoment_unit hi hd.continuous.measurable hr hu, h H hi (k.integrable H) hl⟩⟩

namespace Absorption

/-- First moments in the form used by `Bounds.unit_first` and `Bounds.vertex_first`.
The cutoff and the phase kernel alone determine the required lower bound on `d.A`. -/
theorem first_moments_of_symmetry {Φ W χ : X → ℝ} (k : IsPhaseKernel Φ W)
    (hd : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hr : ∀ x y : X, ‖x‖ = ‖y‖ → χ x = χ y) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Tests, d.χ = χ → d.vertices = dualSecondShell → C ≤ d.A →
      ∀ (γ : Measure X) (z : Sample), Pair γ z.σ → Invariant z.σ →
      z.T = totalPhaseCost γ W → z.l = unitSlope χ z.σ →
      (∀ u ∈ d.units, w u (cut d z u) = z.l • u) ∧
      ∀ p ∈ d.vertices, ‖w p (cut d z p) - z.l • p‖ ≤ d.A * z.T := by
  obtain ⟨c, hc, hl⟩ := k.lower
  obtain ⟨C, hC, h⟩ := firstMoment_vertices hd hs hn hr hc
  refine ⟨C, hC, ?_⟩
  intro d hχ hv ha γ z H hi ht hl'
  have he (p : X) : w p (cut d z p) = firstMoment χ z.σ p := by
    rw [cut, hχ]
    rfl
  rw [hv, ht, hl']
  constructor
  · intro u hu
    rw [he]
    exact firstMoment_unit hi hd.continuous.measurable hr ((d.unit_iff _).mp hu)
  · intro p hp
    rw [he]
    exact (h H hi (k.integrable H) hl p hp).trans
      (mul_le_mul_of_nonneg_right ha (totalPhaseCost_nonneg k.weight_nonneg))

end Absorption

/-- A bound on the radial phase cost for invariant pairs transfers to every
pair with the same constant. -/
theorem IsPhaseKernel.phase_bound_of_symmetric {Φ W : X → ℝ} (k : IsPhaseKernel Φ W)
    (hr : ∀ x y : X, ‖x‖ = ‖y‖ → W x = W y) {C : ℝ}
    (hb : ∀ γ ν, Pair γ ν → Invariant γ → Invariant ν → totalPhaseCost γ W ≤ C * E ν)
    (γ ν : Measure X) (H : Pair γ ν) : totalPhaseCost γ W ≤ C * E ν := by
  rw [← totalPhaseCost_average (k.integrable H) hr, ← E_average H]
  exact hb _ _ (average_pair H) (invariant_average γ) (invariant_average ν)

end
end Cell
