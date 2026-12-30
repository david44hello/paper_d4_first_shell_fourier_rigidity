-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Torus
public import ShellRigidity.TorusCoord

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

theorem coeff_translate {b : Module.Basis ι ℝ E4} {ν : (ι → ℤ) → E4}
    {f : Field} {F : C(UnitAddTorus ι, ℂ)}
    (h : torusFreq b ν) (hd : torusDesc b f F) (m : ι → ℤ) (y : E4) :
    coeffAt b m f y = phase (ν m) y * UnitAddTorus.mFourierCoeff F m := by
  let a := b.equivFun y
  let Q : Set (ι → ℝ) := {z | ∀ i, z i ∈ Set.Ioc (a i) (a i + 1)}
  let G : (ι → ℝ) → ℂ := fun z => mode m z • F (torusMap z)
  have hpre : (fun z : ι → ℝ => z + a) ⁻¹' Q = torusBox ι := by
    ext z
    simp only [Set.mem_preimage, Q, Set.mem_setOf_eq, torusBox, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Ioc, Pi.add_apply]
    constructor <;> intro hz i <;> specialize hz i <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun z : ι → ℝ => z + a) volume volume :=
    measurePreserving_add_right volume a
  rw [UnitAddTorus.mFourierCoeff_eq_integral F m a]
  change coeffAt b m f y = phase (ν m) y * ∫ z in Q, G z
  rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a) G Q,
    hpre, ← integral_const_mul]
  unfold coeffAt
  have hbox : MeasurableSet (torusBox ι) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  refine setIntegral_congr_fun hbox fun z _ => ?_
  change mode m z * (f (b.equivFun.symm z + y) : ℂ) =
    phase (ν m) y * (mode m (z + b.equivFun y) • F (torusMap (z + b.equivFun y)))
  rw [hd (z + b.equivFun y), map_add b.equivFun.symm,
    b.equivFun.symm_apply_apply, smul_eq_mul, ← mul_assoc, dual_cancel h m z y]

end ShellRigidity

end

end
