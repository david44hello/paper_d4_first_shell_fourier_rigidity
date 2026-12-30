-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ScalarLimit
public import ShellRigidity.RawMoment
public import ShellRigidity.RawGap
public import ShellRigidity.SmearPass
public import ShellRigidity.SquareToOne
public import ShellRigidity.ZeroBand
public import ShellRigidity.ProjectedMono
public import ShellRigidity.SmearMeasurable
public import ShellRigidity.ProjectionJoint
public import ShellRigidity.BigProbe

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Construction by mean-square approximation

Choose one rapidly converging sequence of multipliers. The pointwise series
is used first as a measurable function, then convolved with a reproducing kernel.
The multiplier for the Helmholtz equation vanishes on the sphere. -/

variable {P : Measure CountingMeasure} {η : Measure E4}
  {S K : Set E4} {g : ℕ → Test}

theorem raw_ms (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hf : fast η S K g) : convergesMS P (filterAt g 0) (fun X => raw g X 0) := by
  haveI := hp.1
  exact scalar_limit P (filterAt g 0) (fun n => measurable_filter (g n))
    (fun n => (spectral_isometry P η (g n) hp hη (hf.2.1 n).2).1) (raw_gap hp hη hf)

private theorem measurable_at {f : CountingMeasure → E4 → ℝ}
    (hm : Measurable (Function.uncurry f)) (p : E4) :
    Measurable (fun X => f X p) :=
  hm.comp (show Measurable (fun X : CountingMeasure => (X,p)) from
    measurable_id.prodMk measurable_const)

private theorem projected_eq (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hf : fast η S K g) {B : Test} (hb : probe B) {u : CountingMeasure → ℝ}
    (hu : Measurable u)
    (ht : convergesMS P (fun n X => filtered (multiplyTest B (g n)) X 0) u) :
    (fun X => projected g B X 0) =ᵐ[P] u := by
  haveI := hp.1
  have hl := raw_ms hp hη hf
  have hw := raw_weight hp (raw_square hp hη hf hl)
  have h₁ := smear_pass hp (fun n => (hf.2.1 n).2) hw hl hb
  have h₂ := ms_l1 (fun n => measurable_filter (multiplyTest B (g n))) hu ht
  exact l1_unique (u := fun n X => filtered (multiplyTest B (g n)) X 0)
    (f := fun X => projected g B X 0) (g := u)
    h₁.1 h₂.1 h₁.2 h₂.2 (measurable_at (projected_measurable g B) 0) hu

private theorem projected_zero (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hs : selection S) (hf : fast η S K g) (B : Test) (hz : zeroBand B) :
    ∀ᵐ X ∂P, ∀ p, projected g B X p = 0 := by
  have hzero : ∀ᵐ X ∂P, projected g B X 0 = 0 :=
    projected_eq hp hη hf hz.1 measurable_const (zero_band_ms hp hη hs hf hz)
  have hpoint (p : E4) : ∀ᵐ X ∂P, projected g B X p = 0 := by
    have hx : ∀ᵐ X ∂P.map (CountingMeasure.translate (-p)), projected g B X 0 = 0 := by
      rw [hp.2.2]
      exact hzero
    filter_upwards [ae_of_ae_map
      (FirstShell.CampbellDiffraction.measurable_translate (-p)).aemeasurable hx] with X hX
    simpa only [projected_shift, zero_sub, neg_neg] using hX
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq E4
  have hw := raw_weight hp (raw_square hp hη hf (raw_ms hp hη hf))
  filter_upwards [ae_all_iff.mpr (fun n => hpoint (d n)), hw] with X hh hX
  have hcont := (projected_smooth hX B).continuous
  have he : projected g B X = (fun _ => 0) := by
    apply Continuous.ext_on hd hcont continuous_const
    rintro _ ⟨n,rfl⟩
    exact hh n
  exact congrFun he

theorem projected_raw (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hf : fast η S K g) {B : Test} (hb : smoothBand K B) :
    ∀ᵐ X ∂P, (smoothing g B X) 0 = raw g X 0 := by
  have hmul (n : ℕ) : multiplyTest B (g n) = g n := by
    ext ξ : 1
    rw [multiply_eval hb.1]
    by_cases hξ : ξ ∈ tsupport (g n)
    · rw [hb.2 ξ ((hf.2.1 n).1 hξ), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero]
  have hl := raw_ms hp hη hf
  have hu : Measurable (fun X => raw g X 0) :=
    measurable_at (measurable_raw g) 0
  have hw := raw_weight hp (raw_square hp hη hf hl)
  have ht := projected_eq hp hη hf hb.1 hu (by simp_rw [hmul]; exact hl)
  filter_upwards [hw, ht] with X hX he
  simpa only [smoothing, dif_pos (projected_smooth hX B).continuous, ContinuousMap.coe_mk]
    using he

theorem projection_exists : ProjectionExists := by
  intro P η S hp hη hs
  obtain ⟨g,K,hK,hg,hi,hfast⟩ := projection_approximants hp hη hs
  have hf : fast η S K g := ⟨hK,hg,hi,hfast⟩
  obtain ⟨B,hb,h1,_⟩ := big_probe hK
  have hl := raw_ms hp hη hf
  have hw := raw_weight hp (raw_square hp hη hf hl)
  have hc := coupled_aemeasurable (P := P) (g := g) (B := B)
    (hw.mono fun X hX => (projected_smooth hX B).continuous)
  have hmono := projected_mono hw (projected_zero hp hη hs hf) hb
  have hj := coupling_joint hp hc hmono
  refine ⟨P.map (coupled g B), hj, g, K, hK, fun n => ⟨(hg n).1,(hg n).2.2⟩,
    hi, fast_tendsto hf, ?_, ?_⟩
  all_goals
    let err (n : ℕ) (ω : Sample) := (filtered (g n) ω.1 0 - ω.2 0)^2
    have hm (n : ℕ) : Measurable (err n) := by
      have hv : Measurable (fun ω : Sample => ω.2 0) :=
        (show Continuous (fun f : Field => f 0) by fun_prop).measurable.comp measurable_snd
      exact (((measurable_filter (g n)).comp measurable_fst).sub hv).pow_const 2
    have ha (n : ℕ) : (err n ∘ coupled g B) =ᵐ[P]
        fun X => (filterAt g 0 n X - raw g X 0)^2 := by
      filter_upwards [projected_raw hp hη hf (B := B) ⟨hb,h1⟩] with X hX
      change (filtered (g n) X 0 - smoothing g B X 0)^2 = _
      rw [hX]
      rfl
  · intro n
    exact (integrable_map_measure (hm n).aestronglyMeasurable hc).mpr
      ((hl.1 n).congr (ha n).symm)
  · refine hl.2.congr' (Eventually.of_forall fun n => ?_)
    exact (integral_congr_ae (ha n)).symm.trans
      (integral_map hc (hm n).aestronglyMeasurable).symm

end ShellRigidity
