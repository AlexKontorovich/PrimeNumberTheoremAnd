module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The Laplace transform of the sinc function

`∫₀^∞ e^{-ax} sin x / x dx = arctan(1/a)` for `a > 0`, and its Abel limit `π/2` as `a → 0⁺`.
This block is offered to Mathlib as
https://github.com/leanprover-community/mathlib4/pull/46525. Bilateral Laplace inversion at a
Dini point is Tau Ceti's `TauCeti.tendsto_truncated_laplaceInv_of_dini`.
-/

open Real Complex Set MeasureTheory Filter
open scoped Topology

@[expose] public noncomputable section

theorem integral_Ioi_exp_neg_mul_sin (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sin x = 1 / (a ^ 2 + 1) := by
  let z : ℂ := (-(a : ℂ)) + Complex.I
  have hzre : z.re < 0 := by simp [z, ha]
  have hint : Integrable (fun x : ℝ => Complex.exp (z * x)) (volume.restrict (Set.Ioi 0)) := by
    exact integrableOn_exp_mul_complex_Ioi (a := z) hzre 0
  have him := integral_im (μ := volume.restrict (Set.Ioi 0)) hint
  have hpoint : (fun x : ℝ => Real.exp (-a * x) * Real.sin x) =
      fun x : ℝ => (Complex.exp (z * x)).im := by
    funext x
    simp [z, Complex.exp_im, mul_add, mul_comm]
  calc
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sin x
        = ∫ x : ℝ in Set.Ioi 0, (Complex.exp (z * x)).im := by
          rw [hpoint]
    _ = (∫ x : ℝ in Set.Ioi 0, Complex.exp (z * x)).im := by
          simpa using him
    _ = (-Complex.exp (z * (0 : ℝ)) / z).im := by
          rw [integral_exp_mul_complex_Ioi (a := z) hzre 0]
    _ = 1 / (a ^ 2 + 1) := by
          simp [z, Complex.div_im, Complex.normSq]
          ring

/-- The exponentially damped sinc function is integrable on the positive
half-line. -/
theorem integrableOn_exp_neg_mul_sinc (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x) * Real.sinc x) (Set.Ioi 0) := by
  change Integrable (fun x : ℝ => Real.exp (-a * x) * Real.sinc x)
    (volume.restrict (Set.Ioi 0))
  have h_exp : Integrable (fun x : ℝ => Real.exp (-a * x))
      (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0)
    simpa [mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := a) ha
  refine h_exp.mono ?_ ?_
  · exact (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-a * x) * Real.sinc x) (volume.restrict (Set.Ioi 0)))
  · filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one x)

/-- Positive half-line exponential tail with a variable decay constant. -/
theorem integral_Ioi_exp_neg_mul_const (a x : ℝ) (hx : 0 < x) :
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) = Real.exp (-a * x) / x := by
  have h := integral_exp_mul_Ioi (a := -x) (by linarith : -x < 0) a
  calc
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x)
        = ∫ u : ℝ in Set.Ioi a, Real.exp ((-x) * u) := by
          congr with u
          ring_nf
    _ = Real.exp (-a * x) / x := by
          rw [h]
          field_simp [hx.ne']

/-- The pointwise representation of the damped sinc kernel by an exponential
tail integral. -/
theorem integral_Ioi_exp_neg_mul_const_mul_sin (a x : ℝ) (hx : 0 < x) :
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) * Real.sin x =
      Real.exp (-a * x) * Real.sinc x := by
  rw [integral_mul_const]
  rw [integral_Ioi_exp_neg_mul_const a x hx]
  rw [Real.sinc_of_ne_zero hx.ne']
  field_simp [hx.ne']

/-- Product-integrability of the damped sine kernel on `(0,∞) × (a,∞)`.
The proof integrates the `u`-tail first and bounds the inner norm by
`exp (-a*x)` using `|sin x| ≤ x` for `x > 0`. -/
theorem integrable_exp_neg_mul_sin_prod_Ioi (a : ℝ) (ha : 0 < a) :
    Integrable
      (Function.uncurry
        (fun x u : ℝ => Real.exp (-u * x) * Real.sin x))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi a))) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν := volume.restrict (Set.Ioi a)
  change Integrable
      (Function.uncurry
        (fun x u : ℝ => Real.exp (-u * x) * Real.sin x)) (μ.prod ν)
  have hsm : AEStronglyMeasurable
      (Function.uncurry
        (fun x u : ℝ => Real.exp (-u * x) * Real.sin x)) (μ.prod ν) := by
    exact (by fun_prop : AEStronglyMeasurable
      (Function.uncurry
        (fun x u : ℝ => Real.exp (-u * x) * Real.sin x)) (μ.prod ν))
  rw [integrable_prod_iff hsm]
  constructor
  · dsimp [μ]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change Integrable (fun u : ℝ => Real.exp (-u * x) * Real.sin x) ν
    have h_exp : Integrable (fun u : ℝ => Real.exp (-u * x)) ν := by
      dsimp [ν]
      change IntegrableOn (fun u : ℝ => Real.exp (-u * x)) (Set.Ioi a)
      simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) a
    exact h_exp.mul_const (Real.sin x)
  · have h_exp_a : Integrable (fun x : ℝ => Real.exp (-a * x)) μ := by
      dsimp [μ]
      change IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0)
      simpa [mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := a) ha
    refine h_exp_a.mono ?_ ?_
    · exact hsm.norm.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have h_exp_x : Integrable (fun y : ℝ => Real.exp (-y * x)) ν := by
        dsimp [ν]
        change IntegrableOn (fun y : ℝ => Real.exp (-y * x)) (Set.Ioi a)
        simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx0) a
      have h_lhs : Integrable
          (fun y : ℝ => ‖Function.uncurry
            (fun x u : ℝ => Real.exp (-u * x) * Real.sin x) (x, y)‖) ν := by
        simpa [Function.uncurry] using (h_exp_x.mul_const (Real.sin x)).norm
      have h_rhs : Integrable (fun y : ℝ => Real.exp (-y * x) * x) ν :=
        h_exp_x.mul_const x
      calc
        ‖∫ y : ℝ, ‖Function.uncurry
            (fun x u : ℝ => Real.exp (-u * x) * Real.sin x) (x, y)‖ ∂ν‖
            = ∫ y : ℝ, ‖Function.uncurry
                (fun x u : ℝ => Real.exp (-u * x) * Real.sin x) (x, y)‖ ∂ν := by
              rw [Real.norm_eq_abs, abs_of_nonneg]
              exact integral_nonneg fun y => norm_nonneg _
        _ ≤ ∫ y : ℝ, Real.exp (-y * x) * x ∂ν := by
              refine integral_mono_ae h_lhs h_rhs ?_
              filter_upwards with y
              rw [Function.uncurry, Real.norm_eq_abs, abs_mul,
                abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left
                (by simpa [abs_of_pos hx0] using (Real.abs_sin_le_abs (x := x)))
                (Real.exp_pos _).le
        _ = Real.exp (-a * x) := by
              dsimp [ν]
              rw [integral_mul_const]
              rw [integral_Ioi_exp_neg_mul_const a x hx0]
              field_simp [hx0.ne']
        _ = ‖Real.exp (-a * x)‖ := by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The Laplace-regularized one-sided sinc integral. This is the Abelian input
for the classical `∫₀ᴬ sinc -> π/2` route. -/
theorem integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x =
      Real.arctan a⁻¹ := by
  calc
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x
        = ∫ x : ℝ in Set.Ioi 0,
            ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) * Real.sin x := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact (integral_Ioi_exp_neg_mul_const_mul_sin a x hx).symm
    _ = ∫ u : ℝ in Set.Ioi a,
          ∫ x : ℝ in Set.Ioi 0, Real.exp (-u * x) * Real.sin x :=
          integral_integral_swap (integrable_exp_neg_mul_sin_prod_Ioi a ha)
    _ = ∫ u : ℝ in Set.Ioi a, (1 / (u ^ 2 + 1) : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact integral_Ioi_exp_neg_mul_sin u (lt_trans ha hu)
    _ = Real.arctan a⁻¹ := by
          simpa only [one_div, add_comm] using
            integral_Ioi_inv_one_add_sq.trans (Real.arctan_inv_of_pos ha).symm

/-- Abel limit of the Laplace-regularized sinc integral as the damping tends
to zero from the right. -/
theorem tendsto_integral_Ioi_exp_neg_mul_sinc_nhdsGT_zero :
    Filter.Tendsto
      (fun a : ℝ => ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x)
      (𝓝[>] (0 : ℝ)) (𝓝 (π / 2 : ℝ)) := by
  have hinv : Filter.Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] (0 : ℝ)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have harctan : Filter.Tendsto (fun a : ℝ => Real.arctan a⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (π / 2 : ℝ)) :=
    (Real.tendsto_arctan_atTop.comp hinv).mono_right nhdsWithin_le_nhds
  refine harctan.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv a ha).symm
