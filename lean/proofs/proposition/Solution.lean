import Target

open Matrix
open scoped Matrix BigOperators

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

private lemma impossible_trace (W : Mat3) (hw : W * W = 1) (ht : W.trace = 0) :
    False := by
  let P : Mat3 := (2 : ℂ)⁻¹ • (1 + W)
  have hp : P * P = P := by
    simp only [P, Matrix.mul_smul, Matrix.smul_mul, add_mul, mul_add, one_mul, mul_one, hw]
    rw [add_comm W 1, ← smul_add, smul_smul, ← two_smul ℂ (1 + W), smul_smul]
    norm_num
  let f := P.toLin'
  have hf : IsIdempotentElem f := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem f).2 hf).trace
  change LinearMap.trace ℂ _ P.toLin' = _ at htr
  rw [Matrix.trace_toLin'_eq] at htr
  have htP : P.trace = (3 : ℂ)/2 := by
    norm_num [P, Matrix.trace_add, Matrix.trace_smul, ht]
  rw [htP] at htr
  let r := Module.finrank ℂ (LinearMap.range f)
  have hnat : 2 * r = 3 := by
    have hreal := congrArg Complex.re htr
    change ((3 : ℂ) / 2).re = (r : ℂ).re at hreal
    norm_num at hreal
    exact_mod_cast (show (2 : ℝ) * r = 3 by linarith)
  omega

private lemma star_mul_normalized (A B : Mat3)
    (hA : A ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hC : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((-Complex.I) • A + B)) ∈
      Matrix.unitaryGroup (Fin 3) ℂ) :
    (star A * B) * (star A * B) = 1 := by
  let s : ℂ := (Real.sqrt 2 : ℝ)
  have hs : s * s = 2 := by
    dsimp [s]
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hstar : star s = s := Complex.conj_ofReal _
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  let X : Mat3 := (-Complex.I) • A + B
  have hunit := Matrix.mem_unitaryGroup_iff'.mp hC
  change star (s⁻¹ • X) * (s⁻¹ • X) = 1 at hunit
  have hX : star X * X = (2 : ℂ) • (1 : Mat3) := by
    have h : s • (s⁻¹ • X) = X := by rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [← h, star_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hstar, hs, hunit]
  have hAst := Matrix.mem_unitaryGroup_iff'.mp hA
  have hBst := Matrix.mem_unitaryGroup_iff'.mp hB
  have hI : star (-Complex.I) = Complex.I := by simp
  have hII : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [X, star_add, star_smul, hI, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hII, one_smul, hAst, hBst] at hX
  have hcancel : Complex.I • (star A * B) + (-Complex.I) • (star B * A) = 0 := by
    apply add_left_cancel (a := (1 : Mat3) + 1)
    calc
      _ = (2 : ℂ) • (1 : Mat3) := by rw [← hX]; abel
      _ = _ := by rw [two_smul, add_zero]
  have heq : star A * B = star B * A := by
    have hzero : Complex.I • (star A * B - star B * A) = 0 := by
      simpa [smul_sub, neg_smul, sub_eq_add_neg] using hcancel
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)
  calc
    (star A * B) * (star A * B) = (star A * B) * (star B * A) := by
      exact congrArg ((star A * B) * ·) heq
    _ = star A * (B * star B) * A := by noncomm_ring
    _ = 1 := by rw [Matrix.mem_unitaryGroup_iff.mp hB, mul_one, hAst]

theorem wishpool_solution : wishpool_target_prop := by
  rintro ⟨U,hU,hOrth⟩
  let M (j : Fin 3) : Mat3 := Matrix.of fun a t => (U t *ᵥ ngVecs j) a
  have hM (j : Fin 3) : M j ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext t t'
    rw [Matrix.one_apply]
    simpa [M, Matrix.star_apply, Matrix.mul_apply, dotProduct] using hOrth j t t'
  let s : ℂ := (Real.sqrt 2 : ℝ)
  have hv : ngVecs 2 = s⁻¹ • ((-Complex.I) • ngVecs 0 + ngVecs 1) := by
    funext i
    fin_cases i <;> simp [ngVecs, div_eq_mul_inv, mul_comm, s]
  have hrel : M 2 = s⁻¹ • ((-Complex.I) • M 0 + M 1) := by
    ext a t
    change (U t *ᵥ ngVecs 2) a = s⁻¹ * (-Complex.I * (U t *ᵥ ngVecs 0) a + (U t *ᵥ ngVecs 1) a)
    rw [hv, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    rfl
  have hw := star_mul_normalized (M 0) (M 1) (hM 0) (hM 1) (hrel ▸ hM 2)
  have htrace : (star (M 0) * M 1).trace = 0 := by
    have ht (t : Fin 3) : star (U t *ᵥ ngVecs 0) ⬝ᵥ (U t *ᵥ ngVecs 1) = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp (hU t), Matrix.one_mulVec]
      norm_num [ngVecs, dotProduct, Fin.sum_univ_succ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      M, Matrix.of_apply]
    change (∑ t : Fin 3, star (U t *ᵥ ngVecs 0) ⬝ᵥ (U t *ᵥ ngVecs 1)) = 0
    simp [ht]
  exact impossible_trace (star (M 0) * M 1) hw htrace
