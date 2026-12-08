/-
  leo_psi_anchors.lean — OS MARCOS DA REGUA, PROVADOS (nao "medidos"). Lean 4 / Mathlib v4.32.0.

  CORRECAO DE UM ERRO MEU (o Leo pegou): eu havia rotulado Psi=2 (Poisson) e Psi=3pi/8 (GUE)
  como "teoremas profundos (Katz / Montgomery-Odlyzko), nao formalizaveis". ERRADO -- eu
  confundi DUAS coisas:
    * QUAL distribuicao os objetos seguem  -> Katz (Kloosterman->Poisson), Montgomery-Odlyzko
      (zeros de zeta -> GUE). ISSO sim e profundo.
    * O VALOR de Psi DA distribuicao       -> conta ELEMENTAR de momento (Gamma / gaussiana).
  Os MARCOS sao elementares. Aqui estao provados.

  Ferramenta unica: integral_rpow_mul_exp_neg_mul_rpow
      Int_{0}^{inf} x^q e^{-b x^p} dx = b^{-(q+1)/p} (1/p) Gamma((q+1)/p)

  MARCO POISSON (p=1, b=1):  densidade e^{-s} em (0,inf)
      <s>   = Gamma(2) = 1! = 1
      <s^2> = Gamma(3) = 2! = 2
      Psi   = <s^2>/<s>^2 = 2                                   [PROVADO abaixo]

  MARCO GUE (p=2, b=4/pi): densidade de Wigner (32/pi^2) s^2 e^{-4s^2/pi}
      <s>   = (32/pi^2) Int s^3 e^{-(4/pi)s^2} = (32/pi^2)(pi^2/32) = 1
      <s^2> = (32/pi^2) Int s^4 e^{-(4/pi)s^2} = (32/pi^2)(3pi^3/256) = 3pi/8
      Psi   = 3pi/8 ~ 1.178                                     [PROVADO abaixo]

  O que continua profundo (e NAO esta aqui): que os angulos de Kloosterman SEGUEM Poisson
  (Katz) e que os zeros de zeta SEGUEM GUE (Montgomery-Odlyzko). A atribuicao e funda; o
  valor do marco e conta.
-/
import Mathlib

namespace CrivoLeoAnchors
open Real MeasureTheory Set

/-! ## MARCO POISSON: Psi da exponencial = 2 -/

/-- [PROVADO] <s> da exponencial = Gamma(2) = 1. -/
theorem exp_moment_one :
    ∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-1 * x ^ (1 : ℝ)) = 1 := by
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.Gamma_two]

/-- [PROVADO] <s^2> da exponencial = Gamma(3) = 2! = 2. -/
theorem exp_moment_two :
    ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-1 * x ^ (1 : ℝ)) = 2 := by
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- [PROVADO — O MARCO POISSON] Psi = <s^2>/<s>^2 = 2 para a exponencial.
    NAO e Katz: e Gamma(3)/Gamma(2)^2 = 2/1 = 2. Conta. -/
theorem psi_exponential :
    (∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-1 * x ^ (1 : ℝ))) /
      (∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-1 * x ^ (1 : ℝ))) ^ 2 = 2 := by
  rw [exp_moment_one, exp_moment_two]; norm_num

/-! ## MARCO GUE: Psi da densidade de Wigner = 3*pi/8 -/

/-- [PROVADO] Gamma(5/2) = 3*sqrt(pi)/4  (via Gamma(s+1)=s*Gamma(s) duas vezes + Gamma(1/2)=sqrt pi). -/
theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 * Real.sqrt π / 4 := by
  have h32 : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h32]
  ring

/-- [PROVADO] Int_0^inf s^3 e^{-(4/pi)s^2} = pi^2/32  (=> <s> = (32/pi^2)*isso = 1). -/
theorem gue_moment_three :
    ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-(4 / π) * x ^ (2 : ℝ)) = π ^ 2 / 32 := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by positivity)]
  rw [show (-(3 + 1) / 2 : ℝ) = -2 by norm_num, show ((3 + 1) / 2 : ℝ) = 2 by norm_num,
    Real.Gamma_two, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp
  ring

/-- [PROVADO] Int_0^inf s^4 e^{-(4/pi)s^2} = 3*pi^3/256  (=> <s^2> = (32/pi^2)*isso = 3pi/8). -/
theorem gue_moment_four :
    ∫ x in Ioi (0 : ℝ), x ^ (4 : ℝ) * Real.exp (-(4 / π) * x ^ (2 : ℝ)) = 3 * π ^ 3 / 256 := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hsq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt hpi.le
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by positivity)]
  have hb : (0 : ℝ) < 4 / π := by positivity
  have hsp : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr hpi
  rw [show (-(4 + 1) / 2 : ℝ) = -(5 / 2) by norm_num, show ((4 + 1) / 2 : ℝ) = 5 / 2 by norm_num,
    gamma_five_halves]
  have key : (4 / π : ℝ) ^ (-(5 / 2) : ℝ) = π ^ 2 * Real.sqrt π / 32 := by
    have h2 : (4 / π : ℝ) ^ ((5 / 2) : ℝ) = 32 / (π ^ 2 * Real.sqrt π) := by
      rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hb, ← Real.sqrt_eq_rpow]
      have e2 : (4 / π : ℝ) ^ (2 : ℝ) = 16 / π ^ 2 := by
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
        norm_num
      rw [e2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
      field_simp
      ring
    rw [Real.rpow_neg hb.le, h2]
    field_simp
  rw [key]
  field_simp
  nlinarith [hsq, hsp]

/-- [PROVADO] A densidade de Wigner tem <s> = 1 (normalizada). -/
theorem gue_mean_one :
    (32 / π ^ 2) * (∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-(4 / π) * x ^ (2 : ℝ))) = 1 := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rw [gue_moment_three]; field_simp

/-- [PROVADO — O MARCO GUE] Psi da densidade de Wigner (32/pi^2) s^2 e^{-4 s^2/pi} = 3*pi/8.
    NAO e Montgomery-Odlyzko: e <s^2>/<s>^2 = (3pi/8)/1 = 3pi/8. Conta gaussiana. ~ 1.178. -/
theorem psi_gue :
    ((32 / π ^ 2) * ∫ x in Ioi (0 : ℝ), x ^ (4 : ℝ) * Real.exp (-(4 / π) * x ^ (2 : ℝ))) /
      ((32 / π ^ 2) * ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-(4 / π) * x ^ (2 : ℝ))) ^ 2
      = 3 * π / 8 := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rw [gue_moment_three, gue_moment_four]
  field_simp
  ring

end CrivoLeoAnchors
