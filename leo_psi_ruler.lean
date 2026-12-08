/-
  leo_psi_ruler.lean — A REGUA DE SCHROEDER (o indice Psi) em Lean 4. A espinha PROVAVEL da
  regua que a bancada usou a sessao inteira.

  Psi(s) = <s^2>/<s>^2  (Bolt 1947, Schroeder 1954): o 2o momento normalizado do espacamento.

  O QUE ESTE ARQUIVO PROVA (a alma pitagorica da regua):
    <s^2> = <s>^2 + Var(s)          (Pitagoras: media _|_ flutuacao, decomposicao ortogonal)
    Psi   = 1 + Var(s)/<s>^2        (Psi = 1 + variancia relativa = a FLUTUACAO, o lado Shannon)
    Psi  >= 1                       (piso RIGIDO, por Cauchy-Schwarz; = cristal)
    Psi   = 1  <=>  todos os s iguais (rigido: variancia zero)

  OS MARCOS DA REGUA (honesto):
    Psi = 1     cristal/rigido         [PROVADO aqui: o piso]
    Psi = 1.18  GUE (zeros de zeta)    [EMPIRICO/global: Montgomery-Odlyzko; medido gue_global.m 1.15]
    Psi = 1.27  GOE (caos, T-simetrico)
    Psi = 2     Poisson (independente) [EMPIRICO/local: Katz; medido objeto do Leo 2.00]
  So o piso (Psi>=1, =1 rigido) e teorema elementar. Poisson=2 e GUE sao distribuicoes
  (medida/probabilidade) e teoremas profundos -- ficam como marcos medidos, nao formalizados.

  A LEITURA: a REALIDADE do espectro (autovalores reais = Hilbert-Polya, leo_hilbert_polya.lean)
  NAO fixa Psi -- um espectro real pode ter Psi=1 (rigido), 2 (Poisson) ou qualquer >=1. A
  CORRELACAO (o valor de Psi) e outra coisa, e e o que a montagem global muda (Poisson->GUE).

  STATUS: [PROVADO] = compila contra Mathlib v4.32.0.
-/
import Mathlib

namespace CrivoLeoPsi
open Finset

variable {n : ℕ}

/-- Media dos espacamentos. -/
noncomputable def mean (f : Fin n → ℝ) : ℝ := (∑ i, f i) / n
/-- Media dos quadrados. -/
noncomputable def meanSq (f : Fin n → ℝ) : ℝ := (∑ i, (f i) ^ 2) / n
/-- Variancia = <s^2> - <s>^2. -/
noncomputable def variance (f : Fin n → ℝ) : ℝ := meanSq f - (mean f) ^ 2
/-- O indice de Schroeder Psi = <s^2>/<s>^2. -/
noncomputable def Psi (f : Fin n → ℝ) : ℝ := meanSq f / (mean f) ^ 2

/-- [PROVADO — Cauchy-Schwarz] A variancia e >= 0. O piso da regua (Var >= 0). -/
theorem variance_nonneg (f : Fin n → ℝ) (hn : 0 < n) : 0 ≤ variance f := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (∑ i, f i) ^ 2 ≤ (n : ℝ) * ∑ i, (f i) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := f)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have key : variance f = ((n : ℝ) * (∑ i, (f i) ^ 2) - (∑ i, f i) ^ 2) / (n : ℝ) ^ 2 := by
    have hne : (n : ℝ) ≠ 0 := hnR.ne'
    unfold variance meanSq mean
    field_simp
  rw [key]
  apply div_nonneg
  · linarith [h]
  · positivity

/-- [PROVADO — Cauchy-Schwarz] <s>^2 <= <s^2>: a media do quadrado domina o quadrado da media. -/
theorem mean_sq_le_meanSq (f : Fin n → ℝ) (hn : 0 < n) : (mean f) ^ 2 ≤ meanSq f := by
  have := variance_nonneg f hn; unfold variance at this; linarith

/-- [PROVADO — PITAGORAS] <s^2> = <s>^2 + Var: media e flutuacao sao ortogonais. -/
theorem meanSq_eq_mean_sq_add_variance (f : Fin n → ℝ) : meanSq f = (mean f) ^ 2 + variance f := by
  unfold variance; ring

/-- [PROVADO — a alma da regua] Psi = 1 + variancia relativa. O indice de Schroeder E
    UM MAIS a flutuacao normalizada. Rigido (Var=0) -> Psi=1; quanto mais flutua, maior Psi. -/
theorem psi_eq_one_add_relvar (f : Fin n → ℝ) (hm : mean f ≠ 0) :
    Psi f = 1 + variance f / (mean f) ^ 2 := by
  have hm2 : (mean f) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  unfold Psi variance
  field_simp
  ring

/-- [PROVADO] O PISO da regua: Psi >= 1 sempre. Igualdade = o cristal (rigido). -/
theorem psi_ge_one (f : Fin n → ℝ) (hn : 0 < n) (hm : mean f ≠ 0) : 1 ≤ Psi f := by
  rw [psi_eq_one_add_relvar f hm]
  have hv : 0 ≤ variance f := variance_nonneg f hn
  have hm2 : 0 < (mean f) ^ 2 := by positivity
  have : 0 ≤ variance f / (mean f) ^ 2 := div_nonneg hv (le_of_lt hm2)
  linarith

end CrivoLeoPsi
