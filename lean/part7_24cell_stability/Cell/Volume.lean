-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Lattices
public import Cell.Geometry
public import Cell.Comb

/-! # Volume and tiling of the reciprocal Voronoi cell -/

@[expose] public section
noncomputable section
namespace Cell

open MeasureTheory Set
open scoped ENNReal

/-! ## Decomposition by the dual lattice -/

theorem countable_dual : Countable dual := by
  let z (a : Fin 4 → ℤ) : X := WithLp.toLp 2 fun i => (a i : ℝ)
  let w (a : Fin 4 → ℤ) : X := WithLp.toLp 2 fun i => (a i : ℝ) + 1 / 2
  have hs : dual ⊆ range z ∪ range w := by
    rintro x (hx | hx)
    · choose a ha using hx
      exact Or.inl ⟨a, by ext i; exact (ha i).symm⟩
    · choose a ha using hx
      exact Or.inr ⟨a, by ext i; exact (ha i).symm⟩
  exact (((countable_range z).union (countable_range w)).mono hs).to_subtype

/-- Away from the translated boundaries, each point belongs to exactly one tile. -/
theorem ae_existsUnique_dual_sub_mem_V :
    ∀ᵐ x : X ∂volume, ∃! p : dual, x - p.val ∈ V := by
  have : Countable dual := countable_dual
  have hn : ∀ᵐ y : X ∂volume, y ∉ frontier V := by
    simpa [ae_iff] using volume_frontier_V
  have havoid : ∀ᵐ x : X ∂volume, ∀ p : dual, x - p.val ∉ frontier V :=
    ae_all_iff.mpr fun p => (measurePreserving_sub_right volume p.val).quasiMeasurePreserving.ae hn
  filter_upwards [havoid] with x hx
  obtain ⟨p, hp, hxp⟩ := exists_dual_sub_mem_V x
  have hi : x - p ∈ interior V := by
    by_contra h
    exact hx ⟨p, hp⟩ ⟨subset_closure hxp, h⟩
  exact ⟨⟨p, hp⟩, hxp, fun q hq =>
    Subtype.ext (eq_of_dual_sub_mem_interior_V hp q.property hi hq).symm⟩

/-- Split a measurable set by the reflected translates of a fundamental domain.
The reflection makes the summands symmetric in the two sets. -/
private theorem volume_decomposition {S T : Set X} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (htile : ∀ᵐ z : X ∂volume, ∃! p : dual, z - p.val ∈ T) (x : X) :
    (∑' p : dual, volume {y | y ∈ S ∧ x - p.val - y ∈ T}) = volume S := by
  have : Countable dual := countable_dual
  let f (p : dual) := {y | y ∈ S ∧ x - p.val - y ∈ T}
  have hm (p : dual) : MeasurableSet (f p) :=
    hS.inter (hT.preimage (Measure.measurePreserving_sub_left volume (x - p.val)).measurable)
  have hc : ∀ᵐ y : X ∂volume, ∃! p : dual, x - p.val - y ∈ T := by
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      htile] with y hy
    simpa only [sub_right_comm x y] using hy
  have hd : Pairwise (Function.onFun (AEDisjoint volume) f) := by
    intro p q hpq
    have hn : ∀ᵐ y : X ∂volume, y ∉ f p ∩ f q := by
      filter_upwards [hc] with y hy
      exact fun h => hpq (hy.unique h.1.2 h.2.2)
    simpa [ae_iff, AEDisjoint] using hn
  rw [← measure_iUnion₀ hd (fun p => (hm p).nullMeasurableSet)]
  apply measure_congr
  filter_upwards [hc] with y hy
  rw [mem_iUnion]
  obtain ⟨p, hp, _⟩ := hy
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨p, h, hp⟩⟩

private theorem volume_piece_comm {S T : Set X} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (a : X) :
    volume {y | y ∈ S ∧ a - y ∈ T} = volume {y | y ∈ T ∧ a - y ∈ S} := by
  have hm := Measure.measurePreserving_sub_left (volume : Measure X) a
  have h : MeasurableSet {y | y ∈ T ∧ a - y ∈ S} :=
    hT.inter (hS.preimage hm.measurable)
  rw [← hm.measure_preimage h.nullMeasurableSet]
  simp only [preimage_ofPred_eq, sub_sub_cancel, and_comm]

/-! ## A rectangular fundamental domain

The first coordinate selects one of the two cosets of the integer lattice.
In each of the other three coordinates the interval has length one.
-/

private def width (i : Fin 4) : ℝ := if i = 0 then 1 / 2 else 1

private def box : Set X := {y | ∀ i, y i ∈ Ico 0 (width i)}

private theorem measurableSet_box : MeasurableSet box := by
  simp only [box, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem volume_box : volume.real box = rho := by
  have he : box = (WithLp.ofLp : X → (Fin 4 → ℝ)) ⁻¹'
      univ.pi (fun i => Ico (0 : ℝ) (width i)) := by
    ext y
    simp [box, mem_pi]
  have hm : MeasurableSet (univ.pi (fun i => Ico (0 : ℝ) (width i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [measureReal_def, he, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    hm.nullMeasurableSet, Real.volume_pi_Ico, Fin.prod_univ_four]
  norm_num [width, rho]

private theorem exists_dual_sub_mem_box (x : X) : ∃ p : dual, x - p.val ∈ box := by
  let c : ℝ := if x 0 - ⌊x 0⌋ < 1 / 2 then 0 else 1 / 2
  let p : X := WithLp.toLp 2 fun i => (⌊x i - c⌋ : ℝ) + c
  have hp : p ∈ dual := by
    have hc : c = 0 ∨ c = 1 / 2 := by unfold c; split <;> simp
    rcases hc with hc | hc
    · exact Or.inl fun i => ⟨⌊x i - c⌋, by simp [p, hc]⟩
    · exact Or.inr fun i => ⟨⌊x i - c⌋, by simp [p, hc]⟩
  refine ⟨⟨p, hp⟩, fun i => ?_⟩
  change x i - ((⌊x i - c⌋ : ℝ) + c) ∈ Ico 0 (width i)
  refine ⟨by linarith [Int.floor_le (x i - c)], ?_⟩
  by_cases hi : i = 0
  · subst i
    have hc : (⌊x 0⌋ : ℝ) ≤ x 0 - c ∧ x 0 - c < (⌊x 0⌋ : ℝ) + 1 / 2 := by
      unfold c
      split <;> constructor <;> linarith [Int.floor_le (x 0), Int.lt_floor_add_one (x 0)]
    rw [Int.floor_eq_iff.mpr ⟨hc.1, by linarith [hc.2]⟩, width, ite_eq_left rfl]
    linarith [hc.2]
  · rw [width, ite_eq_right hi]
    linarith [Int.lt_floor_add_one (x i - c)]

private theorem existsUnique_dual_sub_mem_box (x : X) : ∃! p : dual, x - p.val ∈ box := by
  obtain ⟨p, hp⟩ := exists_dual_sub_mem_box x
  refine ⟨p, hp, fun q hq => ?_⟩
  have hb (i : Fin 4) : |(q.val - p.val) i| < width i := by
    have ha := hp i
    have hc := hq i
    simp only [mem_Ico, PiLp.sub_apply] at ha hc
    rw [PiLp.sub_apply, abs_lt]
    constructor <;> linarith
  rcases sub_mem_dual q.property p.property with hint | hhalf
  · apply Subtype.ext
    apply sub_eq_zero.mp
    ext i
    obtain ⟨n, hn⟩ := hint i
    have hlt : |(n : ℝ)| < 1 := by
      rw [← hn]
      exact (hb i).trans_le (by unfold width; split <;> norm_num)
    have hlt' : |n| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hlt'
    simp [hn, show n = 0 by omega]
  · obtain ⟨n, hn⟩ := hhalf 0
    have hlt := hb 0
    rw [hn, width, ite_eq_left rfl, abs_lt] at hlt
    have h : (-1 : ℤ) < n ∧ n < 0 := by
      exact_mod_cast (show (-1 : ℝ) < n ∧ (n : ℝ) < 0 by constructor <;> linarith)
    omega

/-- The Voronoi cell has the same volume as the rectangular fundamental domain. -/
theorem volume_V : volume.real V = rho := by
  have hb := Filter.Eventually.of_forall (f := ae (volume : Measure X))
    existsUnique_dual_sub_mem_box
  have he : volume V = volume box := by
    rw [← volume_decomposition measurableSet_V measurableSet_box hb 0,
      ← volume_decomposition measurableSet_box measurableSet_V ae_existsUnique_dual_sub_mem_V 0]
    exact tsum_congr fun _ => volume_piece_comm measurableSet_V measurableSet_box _
  rw [measureReal_def, he]
  exact volume_box

@[simp] theorem h_zero : h 0 = 1 := by
  have h0 : h 0 = volume.real V / rho := by simp [h]
  rw [h0, volume_V, div_self (by norm_num [rho])]

theorem h_le_one (x : X) : h x ≤ 1 := (h_le_h_zero x).trans_eq h_zero

/-! ## The overlap partition of unity -/

/-- Integrating the tiling over the cell removes the exceptional set of
boundary points, so the overlap identity holds for every displacement. -/
theorem hasSum_h_sub_dual (x : X) : HasSum (fun p : dual => h (x - p.val)) 1 := by
  let f (p : dual) := {y | y ∈ V ∧ x - p.val - y ∈ V}
  have hs : (∑' p : dual, volume (f p)) = volume V :=
    volume_decomposition measurableSet_V measurableSet_V ae_existsUnique_dual_sub_mem_V x
  have hfin (p : dual) : volume (f p) ≠ ⊤ :=
    (measure_lt_top_mono (show f p ⊆ V from fun _ hy => hy.1) isCompact_V.measure_lt_top).ne
  have hsum := ENNReal.hasSum_toReal (hs ▸ isCompact_V.measure_lt_top.ne :
    (∑' p : dual, volume (f p)) ≠ ⊤)
  rw [← ENNReal.tsum_toReal_eq hfin, hs, ← measureReal_def, volume_V] at hsum
  have heq (p : dual) : h (x - p.val) = (volume (f p)).toReal / rho := by
    have hneg (y : X) : -y ∈ V ↔ y ∈ V := by simp [V]
    have he : {y | y ∈ V ∧ y - (x - p.val) ∈ V} = f p := by
      ext y
      simp only [f, mem_ofPred_eq, ← neg_sub (x - p.val) y, hneg]
    rw [h, he, measureReal_def]
  simp_rw [heq]
  simpa only [div_self (by norm_num [rho] : rho ≠ 0)] using hsum.div_const rho

theorem tsum_h_sub_dual (x : X) : (∑' p : dual, h (x - p.val)) = 1 :=
  (hasSum_h_sub_dual x).tsum_eq

/-- Convolution of the normalized overlap with the dual comb is constant. -/
theorem integral_h_sub_comb_dual (x : X) : (∫ p, h (x - p) ∂comb dual) = 1 := by
  have : Countable dual := countable_dual
  rw [comb_diracs, integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
  simpa using tsum_h_sub_dual x

/-- Integrating the partition of unity against an arbitrary integrable weight.
The series of absolute values in the integrand sums to the absolute weight. -/
theorem hasSum_integral_h_dual {μ : Measure X} {β : X → ℝ} (hβ : Integrable β μ) :
    HasSum (fun p : dual => ∫ x, h (p.val - x) * β x ∂μ) (∫ x, β x ∂μ) := by
  have : Countable dual := countable_dual
  have hs (x : X) (b : ℝ) : HasSum (fun p : dual => h (p.val - x) * b) b := by
    have he (p : dual) : h (x - p.val) = h (p.val - x) := by rw [← h_neg, neg_sub]
    simpa only [he, one_mul] using (hasSum_h_sub_dual x).mul_right b
  refine hasSum_integral_of_dominated_convergence
    (F := fun (p : dual) x => h (p.val - x) * β x)
    (fun p x => h (p.val - x) * ‖β x‖) ?_ ?_ ?_ ?_ ?_
  · intro p
    exact (continuous_h.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hβ.aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (h_nonneg _)]
  · exact Filter.Eventually.of_forall fun x => (hs x ‖β x‖).summable
  · simp_rw [fun x => (hs x ‖β x‖).tsum_eq]
    exact hβ.norm
  · exact Filter.Eventually.of_forall fun x => hs x (β x)

/-- The lattice sum in (9) for smoothing by any kernel of integral one. -/
theorem tsum_smooth_h_dual {β : X → ℝ} (hβ : Integrable β) (h₁ : (∫ x, β x) = 1) :
    (∑' p : dual, ∫ x, h (p.val - x) * β x) = 1 :=
  (hasSum_integral_h_dual hβ).tsum_eq.trans h₁

end Cell
