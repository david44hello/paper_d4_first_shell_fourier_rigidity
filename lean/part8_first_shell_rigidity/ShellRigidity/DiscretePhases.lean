-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem discrete_phase {X : CountingMeasure} (hs : SiteSpan X) :
    DiscreteTopology (phaseGroup X) := by
  let D : Set E4 := {d | ∃ p q : E4, X.mult p ≠ 0 ∧ X.mult q ≠ 0 ∧ d = p - q}
  obtain ⟨S, hsub, hspan, hlin⟩ := exists_linearIndependent ℝ D
  haveI : Finite S := hlin.finite
  have hisol : ∀ᶠ v : phaseGroup X in 𝓝 0, v = 0 := by
    have hsmall : ∀ᶠ v : phaseGroup X in 𝓝 0, ∀ d : S,
        |⟪(v : E4), (2 : ℝ) • (d : E4)⟫_ℝ| < 1 := by
      rw [Filter.eventually_all]
      intro d
      have hc : Continuous (fun v : phaseGroup X =>
          |⟪(v : E4), (2 : ℝ) • (d : E4)⟫_ℝ|) := by
        fun_prop
      exact (hc.tendsto 0).eventually
        (Iio_mem_nhds (show _ < (1 : ℝ) by simp))
    filter_upwards [hsmall] with v hv
    have hz (d : E4) (hd : d ∈ S) : ⟪(v : E4), d⟫_ℝ = 0 := by
      have hlt := hv ⟨d, hd⟩
      change |⟪(v : E4), (2 : ℝ) • d⟫_ℝ| < 1 at hlt
      obtain ⟨p, q, hp, hq, rfl⟩ := hsub hd
      obtain ⟨k, hk⟩ := v.property p q hp hq
      rw [hk, abs_lt] at hlt
      have hlo : -1 < k := by exact_mod_cast hlt.1
      have hhi : k < 1 := by exact_mod_cast hlt.2
      have hk0 : k = 0 := by omega
      rw [real_inner_smul_right, hk0, Int.cast_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left two_ne_zero
    apply Subtype.ext
    change (v : E4) = 0
    refine hs (v : E4) ?_
    intro p q hp hq
    have hmem : p - q ∈ Submodule.span ℝ S := by
      rw [hspan]
      exact Submodule.subset_span (show p - q ∈ D from ⟨p, q, hp, hq, rfl⟩)
    exact Submodule.span_induction (p := fun y _ => ⟪(v : E4), y⟫_ℝ = 0)
      hz
      (inner_zero_right _)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [real_inner_smul_right, hx, mul_zero])
      hmem
  refine ⟨le_antisymm ?_ bot_le⟩
  intro U _
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hc : Continuous (fun w : phaseGroup X => w - v) :=
    continuous_id.sub continuous_const
  have ht : Tendsto (fun w : phaseGroup X => w - v) (𝓝 v) (𝓝 0) := by
    simpa only [sub_self] using hc.tendsto v
  filter_upwards [ht.eventually hisol] with w hw
  exact (sub_eq_zero.mp hw).symm ▸ hv

theorem short_finite {X : CountingMeasure} (hs : SiteSpan X) :
    {v : E4 | v ∈ phaseGroup X ∧ v ≠ 0 ∧ ‖v‖ < 1}.Finite := by
  letI : DiscreteTopology (phaseGroup X) := discrete_phase hs
  have hclosed : IsClosed (phaseGroup X : Set E4) := by
    apply AddSubgroup.isClosed_of_discrete
  have hcompact : IsCompact (Metric.closedBall (0 : E4) 1 ∩ (phaseGroup X : Set E4)) :=
    (isCompact_closedBall _ _).inter_right hclosed
  have hisol (v : phaseGroup X) :
      ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ ({v} : Set (phaseGroup X)) :=
    Metric.isOpen_iff.mp (isOpen_discrete _) v (Set.mem_singleton v)
  choose r hr hball using hisol
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun v : phaseGroup X => Metric.ball (v : E4) (r v))
    (fun _ => Metric.isOpen_ball)
    (by
      rintro v ⟨_, hv⟩
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr ⟨v, hv⟩)⟩)
  refine (t.finite_toSet.image (fun w : phaseGroup X => (w : E4))).subset ?_
  rintro v ⟨hv, _, hlt⟩
  have hb : v ∈ Metric.closedBall (0 : E4) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hlt.le
  obtain ⟨w, hw, hmem⟩ := Set.mem_iUnion₂.mp (ht ⟨hb, hv⟩)
  have heq : (⟨v, hv⟩ : phaseGroup X) = w :=
    hball w (show (⟨v, hv⟩ : phaseGroup X) ∈ Metric.ball w (r w) from hmem)
  exact ⟨w, hw, congrArg (fun z : phaseGroup X => (z : E4)) heq.symm⟩

end ShellRigidity
