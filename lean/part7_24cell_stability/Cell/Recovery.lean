-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Equality
public import Cell.Boundary

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-! # From a good local patch to global rigidity -/

/-- Pairwise differences in one ball lie close to the oriented lattice. -/
def GoodPatch (μ : Measure X) (O : Orientation) (m : ℝ) : Prop :=
  ∃ a : X, ∀ x ∈ closedBall a m, 0 < μ {x} →
    ∀ y ∈ closedBall a m, 0 < μ {y} → infDist (O.symm (x - y)) L < m⁻¹

/-- A local recognition estimate, before the regular-ball theorem is used. -/
def PatchRecognition : Prop :=
  ∀ e r : ℝ, 0 < e → e ≤ 1 → 0 < r → ∃ m : ℝ, 1 ≤ m ∧
    ∀ (μ : Measure X) (O : Orientation), Counting μ → Gap μ →
      GoodPatch μ O m → RegularBall μ e r

/-- If no patch is good, local pair errors are visible in the limit. -/
def PatchDetection : Prop :=
  ∀ m : ℝ, 1 ≤ m → ∃ b : ℝ, 0 < b ∧
    ∀ (μ γ ν : Measure X) (O : Orientation), Counting μ → Diffraction μ γ ν →
      ¬ GoodPatch μ O m → b ≤ dev (2*m+1) L (γ.map O.symm)

def OrientedExcess (ν : Measure X) (O : Orientation) : ℝ :=
  ∫ ξ, h (O.symm ξ) ∂(ν - Measure.dirac 0)

def RotatePairs : Prop := ∀ γ ν : Measure X, Pair γ ν → ∀ O : Orientation,
  Pair (γ.map O.symm) (ν.map O.symm) ∧ E (ν.map O.symm) = OrientedExcess ν O

/-- In addition to density, the gap supplies a uniform local mass bound
and excludes the punctured open unit ball in diffraction. -/
def GapBounds : Prop :=
  ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ μ γ ν : Measure X, Counting μ → Gap μ → Diffraction μ γ ν →
    ν (closedBall (0 : X) (Real.sqrt 2)) ≤ M ∧
    (ν - Measure.dirac (0 : X)) (ball 0 1) = 0

theorem dev_le_loss {γ ν : Measure X} (hp : Pair γ ν) (D : ℝ) :
    dev D L γ ≤ loss D γ ν := by
  unfold loss
  linarith only [origin_lower hp.tbγ hp.originγ, origin_lower hp.tbν hp.originν,
    dev_nonneg D dual ν]

/-- The choice of scale for the local test is independent of all configurations
and orientations. The resulting excess bound holds for every diffraction limit. -/
theorem uniform_excess (hs : Stability) (hp : PairAndSupport) (ho : RotatePairs)
    (hdet : PatchDetection) (hrec : PatchRecognition) (hball : OneBall) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ γ ν : Measure X, Counting μ → Gap μ → ¬ IsCheckerboard μ →
      Diffraction μ γ ν → ∀ O : Orientation, c ≤ OrientedExcess ν O := by
  obtain ⟨e, r, he, he', hr, hH⟩ := hball
  obtain ⟨m, hm, hmreg⟩ := hrec e r he he' hr
  obtain ⟨b, hb, hbd⟩ := hdet m hm
  obtain ⟨C, hC, hc⟩ := hs (2*m+1) (by linarith)
  refine ⟨b / C, div_pos hb hC, ?_⟩
  intro μ γ ν hμ hg hne hd O
  have hbad : ¬ GoodPatch μ O m := fun h => hne (hH μ hμ hg (hmreg μ O hμ hg h))
  obtain ⟨hq, hE⟩ := ho γ ν (hp μ γ ν hμ hd).1 O
  rw [div_le_iff₀ hC, mul_comm, ← hE]
  exact (hbd μ γ ν O hμ hd hbad).trans ((dev_le_loss hq _).trans (hc _ _ hq))

/-- The unit gap gives density one half in growing balls with arbitrary centers. It
allows selection of one actual diffraction limit to which the mass test applies. -/
theorem gap_has_diffraction (hcl : ClusterExistence) (hde : DiffractionExistence)
    (hu : UniformDensity) {μ : Measure X} (hμ : Counting μ) (hg : Gap μ) :
    ∃ γ ν : Measure X, Diffraction μ γ ν := by
  let a : ℕ → X := fun _ => 0
  let R : ℕ → ℝ := fun n => n
  have hR : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop
  have hD := hu μ hμ hg a R hR
  obtain ⟨σ, γ, hσ, hl⟩ := hcl μ hμ a R hR hD
  have hR' := hR.comp hσ.tendsto_atTop
  have hD' : Density μ (a ∘ σ) (R ∘ σ) := hD.comp hσ.tendsto_atTop
  obtain ⟨ν, hp⟩ := hde μ hμ _ _ hR' hD' γ hl
  let := hp.tbν.locallyFinite
  exact ⟨γ, ν, ⟨_, _, hR', hD', hl⟩, inferInstance, hp.fourier⟩

theorem rigidity_of_mass (hcl : ClusterExistence) (hde : DiffractionExistence)
    (hp : PairAndSupport) (hu : UniformDensity) {η : ℝ} (hη : 0 < η) (hm : MassTest η) :
    RigidityTest η := by
  intro μ hμ hg O s hs hsub hz
  obtain ⟨γ, ν, hd⟩ := gap_has_diffraction hcl hde hu hμ hg
  by_contra hne
  have hzero := (hp μ γ ν hμ hd).2 s hs hz
  exact (ENNReal.ofReal_pos.mpr hη).not_ge
    ((hm μ γ ν hμ hg hne hd O).trans ((measure_mono hsub).trans_eq hzero))

theorem diffraction_reduction (hs : Stability)
    (hcl : ClusterExistence) (hde : DiffractionExistence) (hp : PairAndSupport)
    (hu : UniformDensity) (ho : RotatePairs) (hb : GapBounds)
    (hdet : PatchDetection) (hrec : PatchRecognition) (hball : OneBall) :
    TheoremTwo := by
  obtain ⟨c, hc, hlow⟩ := uniform_excess hs hp ho hdet hrec hball
  obtain ⟨M, hM, hb⟩ := hb
  obtain ⟨η, hη, hmass⟩ := massTest_of_uniform_oriented_excess hM hc
    (fun μ γ ν hμ hg _ hd => (hb μ γ ν hμ hg hd).1)
    (fun μ γ ν hμ hg _ hd => (hb μ γ ν hμ hg hd).2) hlow
  exact ⟨hcl, hde, hp, hu, η, hη, hmass, rigidity_of_mass hcl hde hp hu hη hmass⟩

end Cell
