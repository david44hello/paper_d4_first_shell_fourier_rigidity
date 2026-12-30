-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Atomic
public import Cell.Fourier

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

variable {γ ν : Measure X}

theorem phase_dual {p z : X} (hp : p ∈ dual) (hz : z ∈ L) : phase p z = 1 := by
  obtain ⟨n, hn⟩ := inner_integral hz hp
  rw [phase, Real.fourierChar_apply, real_inner_comm, hn]
  have he : ((2 * Real.pi * -(n : ℝ) : ℝ) : ℂ) * Complex.I =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]

theorem Pair.shift_of_support (hp : Pair γ ν) (hg : ∀ᵐ x ∂γ, x ∈ L) {p : X}
    (hd : p ∈ dual) (f : SchwartzMap X ℂ) :
    shiftIntegral ν f p = ∫ x, f x ∂ν := by
  apply mul_left_cancel₀ (show (rho : ℂ) ≠ 0 by norm_num [rho])
  rw [hp.shiftIntegral_eq, ← hp.fourier]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [phase_dual hd hx, one_mul]

/-- Dual support and a single normalized atom determine the entire reciprocal comb. -/
theorem reciprocal_of_support (hp : Pair γ ν) (hg : ∀ᵐ x ∂γ, x ∈ L)
    (hn : ∀ᵐ x ∂ν, x ∈ dual) (h₀ : ν.real {0} = 1) : ν = comb dual := by
  apply eq_comb_of_atoms isClosed_dual isDiscrete_dual hn
  intro p hpd
  apply Complex.ofReal_injective
  rw [← probe_integral pairwise_dual hn hpd, ← h₀, ← probe_integral pairwise_dual hn zero_mem_dual]
  simpa only [shiftIntegral, sub_zero] using hp.shift_of_support hg hpd atomicProbe

theorem integrals_of_equal_transform (hp : Pair γ (comb dual)) (f : SchwartzMap X ℂ) :
    (∫ x, f x ∂γ) = ∫ x, f x ∂comb L := by
  have he := (hp.fourier (𝓕⁻ f)).trans (comb_fourier (𝓕⁻ f)).symm
  simpa only [FourierTransform.fourier_fourierInv_eq] using he

theorem physical_of_support (hp : Pair γ (comb dual)) (hg : ∀ᵐ x ∂γ, x ∈ L) :
    γ = comb L := by
  apply eq_comb_of_atoms isClosed_L isDiscrete_L hg
  intro p hpl
  have hs : ∀ᵐ x ∂comb L, x ∈ L := ae_restrict_mem isClosed_L.measurableSet
  have hi := integrals_of_equal_transform hp (shiftTest atomicProbe p)
  simp only [shiftTest_apply] at hi
  rw [probe_integral pairwise_L hg hpl, probe_integral pairwise_L hs hpl] at hi
  rw [Complex.ofReal_injective hi, measureReal_def, comb,
    Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr hpl), Measure.count_singleton, ENNReal.toReal_one]

theorem equality_of_stability (hs : Stability) : EqualityCase := by
  intro γ ν hp
  constructor
  · intro he
    obtain ⟨_, h₀, hg, hn⟩ := zero_rigidity_on_support hs hp he
    have h := reciprocal_of_support hp hg hn h₀
    subst ν
    exact ⟨physical_of_support hp hg, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact E_comb_dual

/-- For the Fourier pairs of Theorem 1, the entire conclusion follows from (1).
Sharpness uses positive multiples of the two unweighted combs. -/
theorem theorem_one_of_stability (hs : Stability) : TheoremOne :=
  ⟨hs, equality_of_stability hs, fun D _ => sharp D⟩

end Cell
