-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs
public import ShellRigidity.AnnularChoice
public import ShellRigidity.TestPairing
public import ShellRigidity.DivideOff
public import ShellRigidity.DivideExtended
public import ShellRigidity.DilateKernel
public import ShellRigidity.ApproxLimit

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

private theorem spec_eq_of_divide {f : Field} (ht : temperate f) (hs : sphereEq f)
    {g h : Test}
    (hd : ∃ q : Test, ∀ u : E4,
      g u - h u = (1 - (‖u‖ : ℂ) ^ 2) * q u) :
    spec f g = spec f h := by
  obtain ⟨q, hq⟩ := hd
  have hF : 𝓕 (g - h) = 𝓕 g - 𝓕 h := by
    let T : Test →L[ℂ] Test := SchwartzMap.fourierTransformCLM ℂ
    exact map_sub T g h
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (hs q (g - h) hq)
  unfold spec integrateTest
  rw [hF, ← integral_sub (integrable_test ht (𝓕 g)) (integrable_test ht (𝓕 h))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact (mul_sub (f y : ℂ) ((𝓕 g) y) ((𝓕 h) y)).symm

private theorem spec_eq_spectralIntegral (f : Field) (g : Test) :
    spec f g = spectralIntegral f g := by
  unfold spec integrateTest spectralIntegral
  rw [SchwartzMap.fourier_coe]

theorem spec_eq {f : Field} (ht : temperate f) (hs : sphereEq f)
    {g h : Test} (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    (he : ∀ᶠ u in 𝓝ˢ (Metric.sphere (0 : E4) 1), g u = h u) :
    spec f g = spec f h := by
  apply spec_eq_of_divide ht hs
  refine off_divide (k := g - h) (hg.sub hh) ?_
  filter_upwards [he] with u hu
  change g u - h u = 0
  exact sub_eq_zero.mpr hu

theorem spec_translated {f : Field} (ht : temperate f) (hs : sphereEq f)
    {g : Test} (hg : HasCompactSupport g)
    (h1 : ∀ᶠ u in 𝓝ˢ (Metric.sphere (0 : E4) 1), g u = 1)
    (x : E4) :
    spectralIntegral f (translated g x) = (f x : ℂ) := by
  obtain ⟨θ, hθ⟩ := cutoff_exists
  obtain ⟨hgs, hgc⟩ := translated_smooth hg x
  let G : Test := hgc.toSchwartzMap hgs
  have hball : Metric.ball (0 : E4) 2 ∈ 𝓝ˢ (Metric.sphere (0 : E4) 1) := by
    refine mem_nhdsSet_iff_forall.mpr ?_
    intro u hu
    apply Metric.isOpen_ball.mem_nhds
    rw [Metric.mem_ball, Metric.mem_sphere.mp hu]
    norm_num
  refine tendsto_nhds_unique ?_ (approximate_identity ht hθ x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  obtain ⟨d, hd, _, hFd⟩ := dilate_test hθ hR
  obtain ⟨hds, hdc⟩ := translated_smooth hd.1 x
  let D : Test := hdc.toSchwartzMap hds
  have he : ∀ᶠ u in 𝓝ˢ (Metric.sphere (0 : E4) 1), G u = D u := by
    filter_upwards [h1, hball] with u hu hmem
    rw [Metric.mem_ball, dist_zero_right] at hmem
    change g u * phase u x = d u * phase u x
    rw [hu, hd.2 u hmem.le]
  calc
    spectralIntegral f (translated g x) = spec f G :=
      (spec_eq_spectralIntegral f G).symm
    _ = spec f D := spec_eq (g := G) (h := D) ht hs hgc hdc he
    _ = spectralIntegral f (translated d x) :=
      spec_eq_spectralIntegral f D
    _ = ∫ y : E4, (f y : ℂ) * approxKernel θ x R y ∂volume := by
      unfold spectralIntegral
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [translated_fourier, hFd, approxKernel]

theorem spec_lifted {f : Field} (ht : temperate f) (hs : sphereEq f)
    {χ : Test} (hχ : annular χ) (x : E4) :
    spectralIntegral f (lifted χ x) = (f x : ℂ) := by
  obtain ⟨hls, hlc⟩ := lifted_smooth hχ x
  obtain ⟨hts, htc⟩ := translated_smooth hχ.1 x
  let L : Test := hlc.toSchwartzMap hls
  let T : Test := htc.toSchwartzMap hts
  calc
    spectralIntegral f (lifted χ x) = spec f L :=
      (spec_eq_spectralIntegral f L).symm
    _ = spec f T :=
      spec_eq_of_divide (g := L) (h := T) ht hs (lifted_divide hχ x)
    _ = spectralIntegral f (translated χ x) :=
      spec_eq_spectralIntegral f T
    _ = (f x : ℂ) := spec_translated ht hs hχ.1 hχ.2.2 x

end ShellRigidity

end

end
