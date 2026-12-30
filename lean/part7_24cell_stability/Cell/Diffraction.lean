-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Uniform
public import Cell.SchwartzLimit
public import Cell.Packing

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

variable {μ γ ν : Measure X} {a : ℕ → X} {R : ℕ → ℝ}

theorem fourier_ball_bound {M : ℝ≥0∞} (hM : M ≠ ∞) (r : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {γ ν : Measure X}, IsFiniteMeasureOnCompacts ν →
      FourierPair γ ν → (∀ b : X, γ (closedBall b 1) ≤ M) →
      ∀ b : X, ν (closedBall b r) ≤ B := by
  apply uniform_fourier_mass hM r
  intro f
  obtain ⟨C, hC, hb⟩ := uniform_integral_norm_schwartz f
  exact ⟨C * M.toReal + 1, by positivity, fun {_} h =>
    (hb hM h).trans (le_add_of_nonneg_right zero_le_one)⟩

def FiniteSpectra : Prop :=
  ∀ (μ : Measure X), TB μ → ∀ (a : X) (r : ℝ), ∃ ν : Measure X,
    IsFiniteMeasureOnCompacts ν ∧ FourierPair (autocorr μ a r) ν

/-- Compactness on the reciprocal side reconstructs the Fourier transform
of the entire limit. No distribution representation theorem is required. -/
theorem Limit.exists_spectrum (hl : Limit μ a R γ) (hμ : TB μ)
    (hd : Density μ a R) (hfinite : FiniteSpectra) :
    ∃ ν : Measure X, TB ν ∧ FourierPair γ ν := by
  choose N hN hp using fun j => hfinite μ hμ (a j) (R j)
  obtain ⟨M, hM, hm⟩ := hd.uniform_autocorr hμ
  obtain ⟨B, hB, hb⟩ := fourier_ball_bound hM 1
  have hn (j : ℕ) := hb (hN j) (hp j) (hm j)
  obtain ⟨σ, ν, hσ, hν, hlim⟩ := exists_vague_subseq N hB hn
  refine ⟨ν, tb_of_vague_limit (μ := N ∘ σ) hB (fun j => hn (σ j)) hlim, ?_⟩
  intro f
  have hleft := (hl.schwartz hd hμ (𝓕 f)).comp hσ.tendsto_atTop
  have hright := (tendsto_schwartz_of_vague (m := N ∘ σ) hB (fun j => hn (σ j)) hlim f).const_mul
    (rho : ℂ)
  apply tendsto_nhds_unique hleft
  exact hright.congr' (Eventually.of_forall fun j => (hp (σ j) f).symm)

/-- The origin lower bound is a separate consequence of the density. -/
def CentralPeak : Prop :=
  ∀ (μ : Measure X), Counting μ → ∀ (a : ℕ → X) (R : ℕ → ℝ), Tendsto R atTop atTop →
    Density μ a R → ∀ γ ν : Measure X, Limit μ a R γ → TB ν → FourierPair γ ν →
      Measure.dirac 0 ≤ ν

theorem diffraction_exists (hfinite : FiniteSpectra) (hc : CentralPeak) :
    DiffractionExistence := by
  intro μ hμ a R hr hd γ hl
  obtain ⟨ν, ht, hp⟩ := hl.exists_spectrum hμ.1 hd hfinite
  exact ⟨ν, hl.translationBounded hd hμ.1, ht, hp, hl.dirac_le hd hμ, hc μ hμ a R hr hd γ ν hl ht hp⟩

/-- Transfer of the two test identities from the configuration to its
normalized autocorrelation by discarding the boundary layer. -/
def TestTransfer : Prop :=
  ∀ μ γ ν : Measure X, Counting μ → Diffraction μ γ ν →
    (∀ s : Set X, IsOpen s → Silent μ s → Silent γ s) ∧ (Gap μ → Gap γ)

def GapCount : Prop :=
  ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ μ : Measure X, Counting μ → Gap μ →
    ∀ a : X, μ (closedBall a 1) ≤ M

theorem pair_support (hex : DiffractionExistence) (ht : TestTransfer) : PairAndSupport := by
  intro μ γ ν hμ hd
  let := hd.2.1
  exact ⟨hd.pair hμ hex, support_of_silent_tests hd.2.2 (ht μ γ ν hμ hd).1⟩

theorem gap_bounds (hex : DiffractionExistence) (ht : TestTransfer) (hcount : GapCount) :
    GapBounds := by
  obtain ⟨M, hM, h⟩ := hcount
  obtain ⟨B, hB, hb⟩ := uniform_physical_mass hM
  obtain ⟨C, hC, hc⟩ := fourier_ball_bound hB (Real.sqrt 2)
  refine ⟨C, hC, ?_⟩
  intro μ γ ν hμ hg hd
  let := hd.2.1
  exact ⟨hc hd.2.1 hd.2.2 (hb hd (h μ hμ hg)) 0,
    no_low_mass_of_tests hd.2.2 (hd.pair hμ hex).originν ((ht μ γ ν hμ hd).2 hg)⟩

theorem from_diffraction_estimates (hs : Stability) (hfinite : FiniteSpectra)
    (hc : CentralPeak) (ht : TestTransfer) (hu : UniformDensity) (hcount : GapCount)
    (hrec : PatchRecognition) (hball : OneBall) : TheoremTwo := by
  have hex := diffraction_exists hfinite hc
  exact diffraction_reduction hs clusterExistence hex (pair_support hex ht) hu rotatePairs
    (gap_bounds hex ht hcount) patchDetection hrec hball

end Cell
