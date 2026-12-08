/-
  grade_mod4.lean — a ARITMETICA da grade dos picos, formalizada.

  Medido nesta sessao (varredura cega de H'' ate 1e5, 1e7 pontos, 9592 cercas):
  os maximos de H''(t) = -sum_{p<=t} (pi^2/p) sin(pi(t-p)/p) caem 100.00% em t = 1 (mod 4).

  Este arquivo prova a parte ARITMETICA do que aquilo implica — que e a parte
  elementar. A parte ANALITICA (por que os maximos estao em 1 mod 4) NAO esta aqui:
  exigiria sum_{p>=3} 1/p^2 < 1/4 mais um argumento de zeros de serie. Ver o final.

  Compilar:  PATH=~/.elan/bin  ;  cd ~/Desktop/mathlib4-master  ;  lake env lean grade_mod4.lean
-/
import Mathlib

namespace GradeMod4

/-- Um primo diferente de 2 e impar, logo cai em 1 ou 3 modulo 4. -/
theorem prime_mod_four (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  omega

/-- **A RIGIDEZ DO GEMEO.** Num par (p, p+2) com p primo impar, EXATAMENTE UM
    membro e = 1 (mod 4) — isto e, exatamente um cai na grade dos picos.
    (Nao precisa de p+2 primo: e so a paridade de p.) -/
theorem twin_exactly_one_on_grid (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p % 4 = 1 ∧ (p + 2) % 4 ≠ 1) ∨ (p % 4 ≠ 1 ∧ (p + 2) % 4 = 1) := by
  have := prime_mod_four p hp h2
  omega

/-- **O COUSIN.** Em (p, p+4) os dois membros tem o MESMO resto mod 4: ou os dois
    caem na grade, ou nenhum. Nunca exatamente um. -/
theorem cousin_both_or_neither (p : ℕ) :
    ((p % 4 = 1) ↔ ((p + 4) % 4 = 1)) := by
  omega

/-- **A RIGIDEZ DO QUADRIGEMEO.** Em {p, p+2, p+6, p+8} com p primo impar,
    EXATAMENTE DOIS membros caem na grade — e sao os extremos ou os do meio. -/
theorem quad_exactly_two_on_grid (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p % 4 = 1 ∧ (p+8) % 4 = 1 ∧ (p+2) % 4 ≠ 1 ∧ (p+6) % 4 ≠ 1) ∨
    (p % 4 ≠ 1 ∧ (p+8) % 4 ≠ 1 ∧ (p+2) % 4 = 1 ∧ (p+6) % 4 = 1) := by
  have := prime_mod_four p hp h2
  omega

/-- **A FASE.** O pico cai no membro INFERIOR sse p = 1 (mod 4), e no SUPERIOR
    sse p = 3 (mod 4). E o deslocamento +-1 do centro. -/
theorem twin_phase (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p % 4 = 1 → (p % 4 = 1 ∧ (p+2) % 4 = 3)) ∧
    (p % 4 = 3 → ((p+2) % 4 = 1 ∧ p % 4 = 3)) := by
  have := prime_mod_four p hp h2
  omega

/-- Entre tres inteiros em PA de razao 2, um e divisivel por 3. -/
theorem three_divides_one_of_three (n : ℕ) :
    3 ∣ n ∨ 3 ∣ (n + 2) ∨ 3 ∣ (n + 4) := by
  omega

/-- **O DESCONTO DO 5 — o unico.** Se n, n+2, n+4 sao todos primos, entao n = 3.
    (E o mod 3: um dos tres e divisivel por 3, logo tem de SER 3.)
    Consequencia: o unico primo que e membro de DOIS gemeos e o 5 — e por isso a
    identidade  #{m = 1 mod 4 : m membro de gemeo}  =  pi_2(x) - 1  perde exatamente 1. -/
theorem only_three_five_seven (n : ℕ) (h0 : n.Prime) (h2 : (n+2).Prime) (h4 : (n+4).Prime) :
    n = 3 := by
  rcases three_divides_one_of_three n with h | h | h
  · -- 3 ∣ n, e n primo ⇒ n = 3
    exact ((Nat.Prime.eq_one_or_self_of_dvd h0 3 h).resolve_left (by norm_num)).symm
  · -- 3 ∣ n+2, e n+2 primo ⇒ n+2 = 3 ⇒ n = 1, mas 1 nao e primo
    have : n + 2 = 3 := ((Nat.Prime.eq_one_or_self_of_dvd h2 3 h).resolve_left (by norm_num)).symm
    have : n = 1 := by omega
    subst this
    exact absurd h0 (by norm_num)
  · -- 3 ∣ n+4, e n+4 primo ⇒ n+4 = 3, impossivel
    have : n + 4 = 3 := ((Nat.Prime.eq_one_or_self_of_dvd h4 3 h).resolve_left (by norm_num)).symm
    omega

/-
  O QUE **NAO** ESTA AQUI, e por que:

  A parte ANALITICA — "os maximos de H'' estao em t = 1 (mod 4)" — exigiria:
    (a) definir H''(t) = -sum_{p<=t} (pi^2/p) sin(pi(t-p)/p) e H'''(t);
    (b) provar  sum_{p>=3} 1/p^2 < 1/4   (medido: 0.2022 < 0.25);
    (c) daí que o termo p=2 domina H''' (pi^3/4 = 7.75 > 6.27 = todo o resto);
    (d) e um argumento de analise real de que isso trava os zeros de H''' no
        padrao do p=2 (periodo 4).
  (b) e uma cota numerica sobre soma de primos — dolorosa mas possivel.
  (d) e o trabalho de verdade. Nao esta feito.

  E A LICAO, honesta: o que e formalizavel aqui e a aritmetica — e a aritmetica e
  TRIVIAL (omega fecha quase tudo). A grade contem exatamente um membro de cada
  gemeo, mas ha um maximo em TODOS os pontos da grade, primo ou nao. A identidade
  #{grade ∩ gemeos} = pi_2(x) - 1 e um SE-E-SOMENTE-SE, nao uma previsao: para
  contar o lado esquerdo voce ja precisa do direito. Mesma armadilha do Clement.
-/

end GradeMod4
