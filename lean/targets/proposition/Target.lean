import Mathlib

open Matrix

/-- The three vectors of the proof of Corollary (cor:vectors) in `ℂ³`:
`v_0 = e_0`, `v_1 = e_1`, `v_2 = (-i e_0 + e_1)/√2`. -/
noncomputable def ngVecs : Fin 3 → (Fin 3 → ℂ) :=
  ![![1, 0, 0], ![0, 1, 0],
    ![-Complex.I / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ), 0]]

/-- Corollary (cor:vectors), three-vector refutation of Conjecture 2 of
arXiv:1409.7740v1/v2: there are no three unitaries `U_0, U_1, U_2` on `ℂ³` such that,
for each `j`, the vectors `{U_t v_j : 0 ≤ t < 3}` are orthonormal. -/
def wishpool_target_prop : Prop :=
  ¬ ∃ U : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ t, U t ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      ∀ (j t t' : Fin 3),
        star (U t *ᵥ ngVecs j) ⬝ᵥ (U t' *ᵥ ngVecs j) = if t = t' then 1 else 0
