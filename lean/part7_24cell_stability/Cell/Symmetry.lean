-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Ridge
public import Cell.Rotation
public import Cell.Lattices
public import Cell.Fourier
public import Cell.Geometry

@[expose] public section
namespace Cell

/-! # Symmetry of the 24-cell and recovery at all unit vectors

Signed permutations and a Hadamard reflection give transitivity on the
unit normals. The full orthogonal stabilizer is finite and preserves both
lattices, the overlap, and the phase cost for radial weights.

For (7) we transport the smoothing probability together with the pair.
Thus even a translation estimate for one pair with one choice of smoothing
law gives recovery at every unit normal, with no averaging of the pair.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace
noncomputable section
namespace Symmetry

/-- Orthogonal maps permuting the unit vectors of the dual lattice. -/
def Preserves (O : Orientation) : Prop := ∀ x : X, O x ∈ U ↔ x ∈ U

variable {O P : Orientation} {u : X}

theorem Preserves.symm (hO : Preserves O) : Preserves O.symm := by
  intro x
  simpa only [O.apply_symm_apply] using (hO (O.symm x)).symm

theorem Preserves.trans (hO : Preserves O) (hP : Preserves P) : Preserves (O.trans P) :=
  fun x => (hP (O x)).trans (hO x)

/-- Signed coordinate permutations, with the signs indexed by the output coordinates. -/
def signedPerm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) : Orientation where
  toFun x := WithLp.toLp 2 fun i => signValue (s i) * x (σ i)
  invFun y := WithLp.toLp 2 fun i => signValue (s (σ.symm i)) * y (σ.symm i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by
    ext i
    simp only [σ.apply_symm_apply]
    cases s (σ.symm i) <;> simp [signValue]
  right_inv y := by
    ext i
    simp only [σ.symm_apply_apply]
    cases s i <;> simp [signValue]
  norm_map' x := by
    change ‖(WithLp.toLp 2 (fun i => signValue (s i) * x (σ i)) : X)‖ = ‖x‖
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, abs_mul,
      abs_signValue, one_mul]
    rw [Equiv.sum_comp σ (fun i => |x i| ^ 2)]

theorem signedPerm_apply (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (x : X) (i : Fin 4) :
    signedPerm σ s x i = signValue (s i) * x (σ i) := rfl

/-- On the finite set of normals, inclusion suffices. -/
theorem preserves_of_mapsTo (hO : MapsTo O U U) : Preserves O := by
  let := finite_U.fintype
  let f : U → U := fun x => ⟨O x, hO x.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (O.injective (congrArg Subtype.val h))
  intro x
  refine ⟨fun hx => ?_, fun hx => hO hx⟩
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨O x, hx⟩
  have he : (y : X) = x := O.injective (congrArg Subtype.val hy)
  exact he ▸ y.property

theorem signedPerm_preserves (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
    Preserves (signedPerm σ s) := by
  apply preserves_of_mapsTo
  intro x hx
  have habs (i : Fin 4) : |signedPerm σ s x i| = |x (σ i)| := by
    rw [signedPerm_apply, abs_mul, abs_signValue, one_mul]
  apply mem_U_iff.mpr
  rcases mem_U_iff.mp hx with ⟨i, hi, hz⟩ | hh
  · refine Or.inl ⟨σ.symm i, by rw [habs, σ.apply_symm_apply, hi], ?_⟩
    intro j hj
    rw [signedPerm_apply, hz _ (mt σ.eq_symm_apply.mpr hj), mul_zero]
  · exact Or.inr fun i => (habs i).trans (hh _)

/-- The unit normal (1, -1, -1, -1) / 2. -/
def normal : X := halfSigns fun i => decide (i = 0)

theorem normal_mem_U : normal ∈ U := halfSigns_mem_U _

theorem twice_normal_mem_L : (2 : ℝ) • normal ∈ L := by
  constructor
  · intro i
    refine ⟨if i = 0 then 1 else -1, ?_⟩
    by_cases hi : i = 0 <;> norm_num [normal, halfSigns, signValue, hi]
  · exact ⟨-1, by norm_num [Fin.sum_univ_four, normal, halfSigns, signValue]⟩

/-- The normalized Hadamard matrix with first row and column positive.
It is the reflection in the hyperplane perpendicular to `normal`. -/
def hadamard : Orientation :=
  (Submodule.span ℝ ({normal} : Set X)).reflection.trans (LinearIsometryEquiv.neg ℝ)

theorem hadamard_apply (x : X) :
    hadamard x = x - ⟪(2 : ℝ) • normal, x⟫ • normal := by
  change -((Submodule.span ℝ ({normal} : Set X)).reflection x) = _
  rw [Submodule.reflection_singleton_apply, normal_mem_U.2, real_inner_smul_left]
  simp [two_smul, two_mul, add_smul, neg_sub]

private def dualGroup : AddSubgroup X where
  carrier := dual
  add_mem' := add_mem_dual
  zero_mem' := zero_mem_dual
  neg_mem' hx := by simpa using sub_mem_dual zero_mem_dual hx

/-- The reflection subtracts an integer multiple of a dual lattice vector. -/
theorem hadamard_preserves : Preserves hadamard := by
  apply preserves_of_mapsTo
  intro x hx
  refine ⟨?_, by rw [hadamard.norm_map, hx.2]⟩
  obtain ⟨n, hn⟩ := inner_integral twice_normal_mem_L hx.1
  rw [hadamard_apply, hn, Int.cast_smul_eq_zsmul]
  exact sub_mem_dual hx.1 (dualGroup.zsmul_mem normal_mem_U.1 n)

theorem v_apply (i : Fin 4) : Ridge.v i = if i = 0 then 1 else 0 := by
  cases i using Fin.cases <;> simp [Ridge.v]

theorem hadamard_v : hadamard Ridge.v = halfSigns (fun _ => true) := by
  have h : ⟪(2 : ℝ) • normal, Ridge.v⟫ = 1 := by
    norm_num [PiLp.inner_apply, Fin.sum_univ_four, normal, halfSigns, signValue, v_apply]
  rw [hadamard_apply, h, one_smul]
  ext i
  fin_cases i <;> norm_num [v_apply, normal, halfSigns, signValue]

/-- Every unit normal is obtained from the first coordinate vector by
a signed permutation, possibly preceded by the Hadamard reflection. -/
theorem exists_of_mem_U (hu : u ∈ U) :
    ∃ O : Orientation, Preserves O ∧ O Ridge.v = u := by
  rw [U_eq] at hu
  rcases hu with ⟨⟨i, b⟩, rfl⟩ | ⟨s, rfl⟩
  · refine ⟨signedPerm (Equiv.swap 0 i) (fun _ => b), signedPerm_preserves _ _, ?_⟩
    ext j
    rw [signedPerm_apply, v_apply]
    simp [signedAxis, ← Equiv.eq_symm_apply]
  · refine ⟨hadamard.trans (signedPerm (Equiv.refl _) s),
      hadamard_preserves.trans (signedPerm_preserves _ _), ?_⟩
    ext i
    rw [LinearIsometryEquiv.trans_apply, hadamard_v, signedPerm_apply]
    change signValue (s i) * (1 / 2) = signValue (s i) / 2
    ring

theorem transitive {w : X} (hu : u ∈ U) (hw : w ∈ U) :
    ∃ O : Orientation, Preserves O ∧ O u = w := by
  obtain ⟨P, hP, rfl⟩ := exists_of_mem_U hu
  obtain ⟨Q, hQ, rfl⟩ := exists_of_mem_U hw
  exact ⟨P.symm.trans Q, hP.symm.trans hQ, by simp⟩

/-! ## The finite symmetry group -/

/-- The orthogonal stabilizer of the unit vectors of the dual lattice. -/
def stabilizer : Subgroup Orientation where
  carrier := {O | Preserves O}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hO hP => Preserves.trans hP hO
  inv_mem' := fun hO => Preserves.symm hO

theorem mem_stabilizer_iff : O ∈ stabilizer ↔ Preserves O := Iff.rfl

/-- The four coordinate images determine an orthogonal map, since they
determine every coordinate of its inverse by taking scalar products. -/
theorem ext_axes (he : ∀ i, O (signedAxis (i, true)) = P (signedAxis (i, true))) : O = P := by
  have hh (x : X) : O.symm x = P.symm x := by
    ext i
    have h : ⟪O.symm x, signedAxis (i, true)⟫ = ⟪P.symm x, signedAxis (i, true)⟫ := by
      rw [O.symm.inner_map_eq_flip, P.symm.inner_map_eq_flip,
        LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_symm, he]
    simpa [inner_signedAxis, signValue] using h
  apply LinearIsometryEquiv.ext
  intro x
  apply P.symm.injective
  rw [← hh (O x), O.symm_apply_apply, P.symm_apply_apply]

instance : Fintype stabilizer := by
  classical
  let := finite_U.fintype
  let f : stabilizer → Fin 4 → U := fun O i =>
    ⟨O.val (signedAxis (i, true)), ((mem_stabilizer_iff.mp O.property) _).mpr (signedAxis_mem_U _)⟩
  refine Fintype.ofInjective f ?_
  intro O P h
  exact Subtype.ext (ext_axes fun i => congrArg Subtype.val (congrFun h i))

theorem stabilizer_transitive {w : X} (hu : u ∈ U) (hw : w ∈ U) :
    ∃ O : stabilizer, O.val u = w := by
  obtain ⟨O, hO, he⟩ := transitive hu hw
  exact ⟨⟨O, hO⟩, he⟩

/-- The symmetry argument in (6). A vector field on the unit normals
commuting with the symmetries has the same scalar coefficient everywhere. -/
theorem equivariant_on_U (f : X → X)
    (hf : ∀ O : Orientation, Preserves O → ∀ u ∈ U, f (O u) = O (f u)) :
    ∃ a : ℝ, ∀ u ∈ U, f u = a • u := by
  let s : Fin 4 → Bool := fun i => decide (i = 0)
  let Q := signedPerm (Equiv.refl _) s
  have hv : Q Ridge.v = Ridge.v := by
    ext i
    by_cases hi : i = 0 <;> simp [Q, signedPerm_apply, v_apply, s, hi, signValue]
  have hfix := hf Q (signedPerm_preserves _ _) _ Ridge.v_mem_U
  rw [hv] at hfix
  have he : f Ridge.v = (f Ridge.v 0) • Ridge.v := by
    ext i
    by_cases hi : i = 0
    · simp [hi, v_apply]
    · have h := congrArg (fun x : X => x i) hfix
      simp [Q, signedPerm_apply, s, hi, signValue] at h
      simp [v_apply, hi]
      linarith
  refine ⟨f Ridge.v 0, fun u hu => ?_⟩
  obtain ⟨O, hO, rfl⟩ := exists_of_mem_U hu
  exact (hf O hO _ Ridge.v_mem_U).trans ((congrArg O he).trans (map_smul O _ _))

/-! ## Geometric and measure invariants -/

theorem Preserves.forall_inner (hO : Preserves O) (x : X) (p : ℝ → Prop) :
    (∀ u ∈ U, p ⟪O x, u⟫) ↔ ∀ u ∈ U, p ⟪x, u⟫ := by
  constructor
  · intro h u hu
    simpa only [O.inner_map_map] using h (O u) ((hO u).mpr hu)
  · intro h u hu
    rw [O.inner_map_eq_flip]
    exact h _ ((hO.symm u).mpr hu)

theorem Preserves.mem_V (hO : Preserves O) (x : X) : O x ∈ V ↔ x ∈ V := by
  rw [mem_V_iff_inner_le, mem_V_iff_inner_le]
  exact hO.forall_inner x (fun t => t ≤ 1 / 2)

theorem Preserves.mem_L (hO : Preserves O) (x : X) : O x ∈ L ↔ x ∈ L := by
  rw [mem_L_iff_inner_U_integral, mem_L_iff_inner_U_integral]
  exact hO.forall_inner x (fun t => ∃ n : ℤ, t = n)

private theorem mapsTo_dual (hO : Preserves O) : MapsTo O dual dual := by
  let G := dualGroup.comap O.toLinearEquiv.toAddMonoidHom
  exact dual_subset_of_unitDirections G (fun u hu => ((hO u).mpr hu).1)

theorem Preserves.mem_dual (hO : Preserves O) (x : X) : O x ∈ dual ↔ x ∈ dual :=
  ⟨fun hx => by simpa using mapsTo_dual hO.symm hx, fun hx => mapsTo_dual hO hx⟩

theorem Preserves.overlap (hO : Preserves O) (ξ : X) : h (O ξ) = h ξ := by
  have hm : MeasurableSet {x | x ∈ V ∧ x - O ξ ∈ V} :=
    measurableSet_V.inter (measurableSet_V.preimage (measurable_id.sub measurable_const))
  have he : O ⁻¹' {x | x ∈ V ∧ x - O ξ ∈ V} = {x | x ∈ V ∧ x - ξ ∈ V} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, ← map_sub, hO.mem_V]
  rw [h, h, measureReal_def, measureReal_def,
    ← O.measurePreserving.measure_preimage hm.nullMeasurableSet, he]

variable {γ ν : Measure X} {W : X → ℝ}

theorem Preserves.E_map (hO : Preserves O) (hν : Measure.dirac 0 ≤ ν) :
    E (ν.map O) = E ν := by
  rw [E, E, map_without_atom hν, (orientation_embedding O).integral_map]
  simp only [hO.overlap]

/-- Invariance of the weight under a single symmetry suffices. -/
theorem Preserves.totalPhaseCost_map (hO : Preserves O) (γ : Measure X)
    (hW : ∀ z, W (O z) = W z) :
    totalPhaseCost (γ.map O) W = totalPhaseCost γ W := by
  symm
  refine Finset.sum_equiv O.toEquiv ?_ ?_
  · intro u
    simp only [Set.Finite.mem_toFinset]
    exact (hO u).symm
  · intro u _
    change phaseCost γ W u = phaseCost (γ.map O) W (O u)
    rw [phaseCost, phaseCost, (orientation_embedding O).integral_map]
    simp only [cosineDeficit, O.inner_map_map, hW]

theorem Preserves.totalPhaseCost_radial (hO : Preserves O) (γ : Measure X)
    (hW : ∀ x y : X, ‖x‖ = ‖y‖ → W x = W y) :
    totalPhaseCost (γ.map O) W = totalPhaseCost γ W :=
  hO.totalPhaseCost_map γ (fun z => hW _ _ (O.norm_map z))

theorem dev_map {S : Set X} (hS : ∀ x : X, O x ∈ S ↔ x ∈ S) (D : ℝ) (μ : Measure X) :
    dev D S (μ.map O) = dev D S μ := by
  have he : O '' S = S := by
    ext x
    refine ⟨?_, fun hx => ⟨O.symm x, (hS _).mp (by simpa), O.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hS y).mpr hy
  have hd (x : X) : infDist (O x) S = infDist x S := by
    simpa only [he] using infDist_image (t := S) (x := x) O.isometry
  rw [dev, dev, (orientation_embedding O).setIntegral_map, O.preimage_closedBall, map_zero]
  simp only [hd]

theorem origin_map (O : Orientation) (μ : Measure X) : (μ.map O).real {0} = μ.real {0} := by
  have he : O ⁻¹' ({0} : Set X) = {0} := by ext x; simp
  rw [measureReal_def, measureReal_def, (orientation_embedding O).map_apply, he]

/-- Invariance of the full left side of (1), prior to averaging. -/
theorem Preserves.loss_map (hO : Preserves O) (D : ℝ) (γ ν : Measure X) :
    loss D (γ.map O) (ν.map O) = loss D γ ν := by
  rw [loss, loss, origin_map, origin_map, dev_map hO.mem_L, dev_map hO.mem_dual]

/-- The first moment assertion of (6) for a symmetric measure and radial
cutoff. The density formulation uses the same localized measure as the
mass and second moment. -/
theorem first_moment_units (hν : ∀ O : Orientation, Preserves O → ν.map O = ν)
    {χ : X → ℝ} (hm : Measurable χ) (hχ : ∀ x y : X, ‖x‖ = ‖y‖ → χ x = χ y) :
    ∃ a : ℝ, ∀ u ∈ U,
      (∫ x, x - u ∂ν.withDensity (fun x => ENNReal.ofReal (χ (x - u)))) = a • u := by
  let f : X → X := fun p => ∫ x, x - p ∂ν.withDensity (fun x => ENNReal.ofReal (χ (x - p)))
  have hf (p : X) : f p = ∫ x, (ENNReal.ofReal (χ (x - p))).toReal • (x - p) ∂ν :=
    integral_withDensity_eq_integral_toReal_smul
      (hm.comp (measurable_id.sub measurable_const)).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  refine equivariant_on_U f ?_
  intro O hO u _
  have hs (x : X) : χ (O x) = χ x := hχ _ _ (O.norm_map x)
  rw [hf, hf]
  conv_lhs => rw [← hν O hO, (orientation_embedding O).integral_map]
  simp only [← map_sub, hs, ← map_smul]
  exact O.toContinuousLinearEquiv.integral_comp_comm
    (fun x => (ENNReal.ofReal (χ (x - u))).toReal • (x - u))

/-! ## Recovery at all unit vectors -/

theorem Preserves.g_map (hO : Preserves O) (ν : Measure X) (x : X) :
    Ridge.g (ν.map O) x = Ridge.g ν (O.symm x) := by
  have he : O ⁻¹' Ridge.hits x = Ridge.hits (O.symm x) := by
    ext ξ
    change x - O ξ ∈ V ↔ O.symm x - ξ ∈ V
    rw [← hO.mem_V (O.symm x - ξ), map_sub, O.apply_symm_apply]
  rw [Ridge.g, Ridge.g, measureReal_def, measureReal_def, (orientation_embedding O).map_apply, he]

theorem Preserves.G_map (hO : Preserves O) (ν β : Measure X) (x : X) :
    Ridge.G (ν.map O) (β.map O) x = Ridge.G ν β (O.symm x) := by
  rw [Ridge.G, Ridge.G, (orientation_embedding O).integral_map]
  simp only [hO.g_map, map_add, O.symm_apply_apply]

variable {β : Measure X} [IsProbabilityMeasure β] {r : ℝ}

/-- Rotate both the pair and its smoothing law. The translation estimate
is needed only for the original pair, even for a nonradial smoothing law. -/
theorem recover_pair (H : Pair γ ν) (hr : 0 < r) (hr' : r < 1 / 10)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ (r / 200) / 10) {D : ℝ}
    (hD : ∀ x : X, ∀ w ∈ U, |Ridge.G ν β x - Ridge.G ν β (x - w)| ≤ D)
    (hu : u ∈ U) :
    1 - 49 * (D + E ν / Ridge.overlapLower (r / 200)) ≤ ν.real (closedBall u r) := by
  obtain ⟨O, hO, rfl⟩ := exists_of_mem_U hu
  let : IsProbabilityMeasure (β.map O.symm) :=
    ⟨by rw [(orientation_embedding O.symm).map_apply, preimage_univ, measure_univ]⟩
  have hs : ∀ᵐ y ∂β.map O.symm, ‖y‖ ≤ (r / 200) / 10 := by
    rw [(orientation_embedding O.symm).ae_map_iff]
    simpa only [O.symm.norm_map] using hβ
  have hb := Ridge.recover_pair (H.oriented O.symm) hr hr' hs (D := D) (by
    intro x w hw
    rw [hO.symm.G_map, hO.symm.G_map, map_sub]
    exact hD (O x) (O w) ((hO w).mpr hw))
  rw [hO.symm.E_map H.originν, measureReal_def, (orientation_embedding O.symm).map_apply,
    O.symm.preimage_closedBall] at hb
  exact hb

/-- A uniform recovery constant at radius `r` for translation constant `C`. -/
def recoveryConstant (r C : ℝ) : ℝ :=
  49 * max C (Ridge.overlapLower (r / 200))⁻¹

theorem recoveryConstant_pos (hr : 0 < r) (C : ℝ) : 0 < recoveryConstant r C := by
  have h := Ridge.overlapLower_pos (show 0 < r / 200 by positivity)
  exact mul_pos (by norm_num) (lt_of_lt_of_le (inv_pos.mpr h) (le_max_right _ _))

/-- Equation (7) for one pair and any choice of smoothing probability.
The coefficient is independent of the pair, the weight and the direction. -/
theorem recover_of_translation (H : Pair γ ν) (hr : 0 < r) (hr' : r < 1 / 10)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ (r / 200) / 10) {C : ℝ}
    (hG : ∀ x : X, ∀ w ∈ U, |Ridge.G ν β x - Ridge.G ν β (x - w)| ≤
      C * Real.sqrt (E ν * totalPhaseCost γ W)) (hu : u ∈ U) :
    1 - recoveryConstant r C * (E ν + Real.sqrt (E ν * totalPhaseCost γ W)) ≤
      ν.real (closedBall u r) := by
  refine le_trans ?_ (recover_pair H hr hr' hβ hG hu)
  apply sub_le_sub_left
  rw [recoveryConstant, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_add, add_comm (C * _), div_eq_mul_inv, mul_comm (E ν) (Ridge.overlapLower _)⁻¹]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (E_nonneg ν))
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Choose the probability and the translation constant at the given radius.
The resulting bound is uniform over all Fourier pairs and all 24 normals. -/
theorem uniform_recovery (hr : 0 < r) (hr' : r < 1 / 10)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ (r / 200) / 10) {C : ℝ}
    (hG : ∀ γ ν : Measure X, Pair γ ν → ∀ x : X, ∀ w ∈ U,
      |Ridge.G ν β x - Ridge.G ν β (x - w)| ≤ C * Real.sqrt (E ν * totalPhaseCost γ W)) :
    ∃ R : ℝ, 0 < R ∧ ∀ γ ν : Measure X, Pair γ ν → ∀ u ∈ U,
      1 - R * (E ν + Real.sqrt (E ν * totalPhaseCost γ W)) ≤ ν.real (closedBall u r) :=
  ⟨recoveryConstant r C, recoveryConstant_pos hr C,
    fun γ ν H _ hu => recover_of_translation H hr hr' hβ (hG γ ν H) hu⟩

end Symmetry
end
end Cell
