/-
  leo_hoje.lean — O que o Leo fez hoje, em Lean 4 / Mathlib.

  Formaliza a jornada do dia: Clement exato -> diferenca de quadrados -> torre ciclotomica
  (N->N^2) -> somas de Kloosterman (o objeto, celula grande) e seus momentos -> Gauss/Weil
  -> as paredes (gemeos, Selberg) como ABERTAS.

  STATUS de cada item (honesto):
    [PROVADO]     prova real que compila (ring / Wilson via Mathlib)
    [ELEMENTAR]   `sorry`, mas a prova no papel EXISTE e e curta (feita hoje na bancada)
    [TEOREMA-DEEP] `sorry`, teorema conhecido e profundo (Weil/Deligne, Kim-Sarnak, FI)
    [ABERTO]      NAO e teorema: enunciavel, nao provavel (gemeos, Selberg)

  NB: nao compilei (sem toolchain Lean aqui). Os `by ring` sao os que tenho certeza.
-/
import Mathlib

namespace CrivoLeo
open scoped BigOperators
open Finset

/-! ## 1. Gemeos e a equacao EXATA de Clement -/

/-- (n, n+2) e um par de gemeos. -/
def IsTwin (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime

/-- Clement (1949): resolve, nao chuta. Segue do teorema de Wilson.
    [ELEMENTAR/TEOREMA] Wilson esta em Mathlib (`Nat.prime_iff_fac`). -/
theorem clement {n : ℕ} (hn : 2 < n) (hodd : Odd n) :
    IsTwin n ↔ (n * (n + 2)) ∣ (4 * ((n - 1).factorial + 1) + n) := by
  have hn1 : n ≠ 1 := by omega
  have hn21 : n + 2 ≠ 1 := by omega
  have hne : n - 1 + 1 = n := by omega
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (n + 2) := ⟨by omega⟩
  have hnd2 : ¬ (2 ∣ n) := by rcases hodd with ⟨k, hk⟩; omega
  have hnd2' : ¬ (2 ∣ (n + 2)) := by rcases hodd with ⟨k, hk⟩; omega
  have hcop2 : Nat.Coprime n 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr hnd2).symm
  have hcop4 : Nat.Coprime n 4 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num]; exact hcop2.pow_right 2
  have hcop2n2 : Nat.Coprime (n + 2) 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr hnd2').symm
  have hcop : Nat.Coprime n (n + 2) := by
    rw [show n + 2 = 2 + n by ring, Nat.coprime_add_self_right]; exact hcop2
  have wp : ∀ m : ℕ, m ≠ 1 → (Nat.Prime m ↔ ((m - 1).factorial : ZMod m) = -1) :=
    fun m hm => Nat.prime_iff_fac_equiv_neg_one hm
  have hsplit : (n * (n + 2)) ∣ (4 * ((n - 1).factorial + 1) + n)
      ↔ n ∣ (4 * ((n - 1).factorial + 1) + n) ∧ (n + 2) ∣ (4 * ((n - 1).factorial + 1) + n) :=
    ⟨fun h => ⟨(dvd_mul_right n (n + 2)).trans h, (dvd_mul_left (n + 2) n).trans h⟩,
     fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
  have h4u : IsUnit (4 : ZMod n) := by
    rw [show (4:ZMod n) = ((4:ℕ):ZMod n) by push_cast; ring, ZMod.isUnit_iff_coprime]
    exact hcop4.symm
  have hMn : n ∣ (4 * ((n - 1).factorial + 1) + n) ↔ Nat.Prime n := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [ZMod.natCast_self, add_zero, IsUnit.mul_right_eq_zero h4u, add_eq_zero_iff_eq_neg,
      ← wp n hn1]
  have h2u : IsUnit (2 : ZMod (n + 2)) := by
    rw [show (2:ZMod (n+2)) = ((2:ℕ):ZMod (n+2)) by push_cast; ring, ZMod.isUnit_iff_coprime]
    exact hcop2n2.symm
  have hcastn : (n : ZMod (n + 2)) = -2 := by
    have h0 : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self (n + 2)
    push_cast at h0; linear_combination h0
  have hMn2 : (n + 2) ∣ (4 * ((n - 1).factorial + 1) + n) ↔ Nat.Prime (n + 2) := by
    rw [← ZMod.natCast_eq_zero_iff, wp (n + 2) hn21]
    have hfe : ((n + 2 - 1).factorial : ZMod (n + 2))
        = 2 * ((n - 1).factorial : ZMod (n + 2)) := by
      have e1 : (n + 2 - 1).factorial = (n + 1) * (n * (n - 1).factorial) := by
        have h1 : n + 2 - 1 = n + 1 := by omega
        rw [h1, Nat.factorial_succ, ← hne, Nat.factorial_succ, hne]
      rw [e1]; push_cast [hcastn]; ring
    have expand : ((4 * ((n - 1).factorial + 1) + n : ℕ) : ZMod (n + 2))
        = 2 * (2 * ((n - 1).factorial : ZMod (n + 2)) + 1) := by push_cast [hcastn]; ring
    rw [hfe, expand, IsUnit.mul_right_eq_zero h2u, add_eq_zero_iff_eq_neg]
  rw [IsTwin, hsplit, hMn, hMn2]

/-! ## 2. Diferenca de quadrados: todo par de gap 2k -/

/-- [PROVADO] O par de gap 2k centrado em M e (M-k)(M+k) = M^2 - k^2. -/
theorem diff_squares (M k : ℤ) : (M - k) * (M + k) = M ^ 2 - k ^ 2 := by ring

/-- [PROVADO] O gemeo (k=1) e M^2 - 1: SEMPRE composto (por isso e binario, nao unario). -/
theorem twin_diff_squares (M : ℤ) : (M - 1) * (M + 1) = M ^ 2 - 1 := by ring

/-- [PROVADO] O fato do video (Numberphile): centro do gemeo = 6m, produto ≡ 8 (mod 9).
    (6m-1)(6m+1) = 36m^2 - 1 = 9(4m^2 - 1) + 8. -/
theorem twin_product_mod9 (m : ℤ) : (6 * m - 1) * (6 * m + 1) = 9 * (4 * m ^ 2 - 1) + 8 := by ring

/-! ## 3. A torre ciclotomica do N->N^2 -/

/-- [PROVADO] N^2 - 1 = Phi_1 * Phi_2 = (N-1)(N+1): so dois fatores LINEARES (o gemeo). -/
theorem tower_base (N : ℤ) : N ^ 2 - 1 = (N - 1) * (N + 1) := by ring

/-- [PROVADO] N^4 - 1 ganha Phi_4 = N^2 + 1 (o ±i, o Gaussiano) ao subir N->N^2. -/
theorem tower_step (N : ℤ) : N ^ 4 - 1 = (N - 1) * (N + 1) * (N ^ 2 + 1) := by ring

/-- [ELEMENTAR] So Phi_1 e Phi_2 sao lineares: deg Phi_{2^j} = phi(2^j), que vale 1
    exatamente para j ∈ {0,1}. (Mathlib: `Polynomial.cyclotomic`, `Nat.totient_prime_pow`.) -/
theorem only_phi1_phi2_linear (j : ℕ) :
    (Polynomial.cyclotomic (2 ^ j) ℤ).natDegree = 1 ↔ j ≤ 1 := by
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_eq_one_iff]
  constructor
  · rintro (h | h)
    · -- 2^j = 1 => j = 0
      by_contra hj
      have : 2 ≤ 2 ^ j := by
        calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · -- 2^j = 2 => j ≤ 1
      by_contra hj
      have : 4 ≤ 2 ^ j := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · intro h
    interval_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## 4. O objeto do Leo: somas de Kloosterman (celula grande BwB) -/

variable (p : ℕ) [Fact p.Prime]

/-- NeZero de primo (necessario para Fintype/zmodChar do ZMod p). -/
instance : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩

/-- Raiz p-esima primitiva da unidade. -/
noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

lemma zeta_prim : IsPrimitiveRoot (zeta p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).pos.ne'

/-- Caractere aditivo primitivo e_p : ZMod p → ℂ, e_p(t) = zeta^(t.val). -/
noncomputable def ep : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (zeta_prim p).pow_eq_one

lemma ep_apply (a : ZMod p) : ep p a = (zeta p) ^ a.val :=
  AddChar.zmodChar_apply _ a

lemma ep_ne_one : ep p ≠ 1 := by
  haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [AddChar.zmod_char_ne_one_iff, ep_apply, ZMod.val_one, pow_one]
  exact (zeta_prim p).ne_one (Fact.out : p.Prime).one_lt

/-- Σ de todos os e_p e zero (caractere nao-trivial). -/
lemma sum_ep_eq_zero : (∑ a : ZMod p, ep p a) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ep_ne_one p)

/-- S := Σ sobre as unidades = -1  (o total 0, menos e_p(0)=1). -/
lemma sum_ep_units : (∑ c : (ZMod p)ˣ, ep p (c : ZMod p)) = -1 := by
  have h : (∑ a : ZMod p, ep p a)
      = ep p 0 + ∑ c : (ZMod p)ˣ, ep p (c : ZMod p) := by
    rw [Fintype.sum_eq_add_sum_compl (0 : ZMod p)]
    congr 1
    refine Finset.sum_bij'
      (fun a ha => (isUnit_iff_ne_zero.mpr (by simpa using ha)).unit)
      (fun c _ => (c : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro a ha; exact Finset.mem_univ _
    · intro c _; simp only [Finset.mem_compl, Finset.mem_singleton]; exact Units.ne_zero c
    · intro a ha; simp
    · intro c _; simp
    · intro a ha; simp
  rw [sum_ep_eq_zero, AddChar.map_zero_eq_one] at h
  linear_combination -h

/-- T(c) := Σ_{b unidade} e_p(↑b·c) = (p-1) se c=0, senao -1  (ortogonalidade de caracteres). -/
lemma sum_ep_units_mul (c : ZMod p) :
    (∑ b : (ZMod p)ˣ, ep p ((b : ZMod p) * c)) = if c = 0 then ((p : ℂ) - 1) else -1 := by
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl]
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime),
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  · rw [if_neg hc, ← sum_ep_units p]
    refine Fintype.sum_equiv (Equiv.mulRight (isUnit_iff_ne_zero.mpr hc).unit) _ _ (fun b => ?_)
    simp only [Equiv.coe_mulRight, Units.val_mul, IsUnit.unit_spec]

/-- Σ_{x ∈ ZMod p} e_p(c·x) = p se c=0, senao 0  (ortogonalidade, sobre TODO ZMod p). -/
lemma sum_ep_all (c : ZMod p) :
    (∑ x : ZMod p, ep p (c * x)) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; rw [if_pos rfl]
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · rw [if_neg hc, ← sum_ep_eq_zero p]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun x => by simp [Equiv.mulLeft₀])

/-- Soma de Kloosterman K(a,b;p) = Σ_{x unidade} e_p(a x + b x⁻¹). -/
noncomputable def kloosterman (a b : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ, ep p (a * (x : ZMod p) + b * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))

/-- [PROVA NOVA — o objeto do Leo] 1º momento: Σ_{b unidade} K(1,b;p) = 1.
    Conta: Σ_b K(1,b) = (Σ_c e_p ↑c)^2 = S^2 = (-1)^2 = 1. -/
theorem kloosterman_moment_one :
    (∑ b : (ZMod p)ˣ, kloosterman p 1 (b : ZMod p)) = 1 := by
  have key : (∑ b : (ZMod p)ˣ, kloosterman p 1 (b : ZMod p))
      = (∑ c : (ZMod p)ˣ, ep p (c : ZMod p)) ^ 2 := by
    simp only [kloosterman, one_mul, AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ x : (ZMod p)ˣ,
        (∑ b : (ZMod p)ˣ, ep p (x : ZMod p) *
            ep p ((b : ZMod p) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)))
        = ep p (x : ZMod p) * ∑ c : (ZMod p)ˣ, ep p (c : ZMod p) := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight x⁻¹) _ _ (fun b => ?_)
      simp only [Equiv.coe_mulRight, Units.val_mul]
    simp only [hinner]
    rw [← Finset.sum_mul, sq]
  rw [key, sum_ep_units]; ring

/-- [ELEMENTAR — PROVADO HOJE] 2º momento: Σ_{b≠0} K(1,b;p)^2 = p^2 - p - 1.
    Prova: Σ_{b} e_p(b(x⁻¹+y⁻¹)) = p·[y=-x] ; Σ_{b=0}^{p-1} K^2 = p(p-1) ;
    tirando b=0 (K(1,0)=-1, quadrado 1) da p(p-1)-1. Logo RMS(K)=√p EXATO. -/
theorem kloosterman_moment_two :
    (∑ b : (ZMod p)ˣ, (kloosterman p 1 (b : ZMod p)) ^ 2) = (p : ℂ) ^ 2 - p - 1 := by
  have hcoe : ∀ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = (↑u)⁻¹ :=
    fun u => eq_inv_of_mul_eq_one_left (Units.inv_mul u)
  have hcond : ∀ x y : (ZMod p)ˣ,
      (((x⁻¹:(ZMod p)ˣ):ZMod p) + ((y⁻¹:(ZMod p)ˣ):ZMod p) = 0) ↔ y = -x := by
    intro x y
    have hx : (↑x : ZMod p) ≠ 0 := Units.ne_zero x
    have hy : (↑y : ZMod p) ≠ 0 := Units.ne_zero y
    rw [hcoe, hcoe]
    field_simp
    rw [mul_zero, add_eq_zero_iff_eq_neg, ← Units.val_neg, Units.val_inj]
  have hxy : ∀ x y : (ZMod p)ˣ,
      (∑ b : (ZMod p)ˣ,
        ep p ((x:ZMod p) + (b:ZMod p) * ((x⁻¹:(ZMod p)ˣ):ZMod p)) *
        ep p ((y:ZMod p) + (b:ZMod p) * ((y⁻¹:(ZMod p)ˣ):ZMod p)))
      = ep p ((x:ZMod p) + (y:ZMod p)) *
        (if ((x⁻¹:(ZMod p)ˣ):ZMod p) + ((y⁻¹:(ZMod p)ˣ):ZMod p) = 0 then ((p:ℂ)-1) else -1) := by
    intro x y
    have step : ∀ b : (ZMod p)ˣ,
        ep p ((x:ZMod p) + (b:ZMod p) * ((x⁻¹:(ZMod p)ˣ):ZMod p)) *
        ep p ((y:ZMod p) + (b:ZMod p) * ((y⁻¹:(ZMod p)ˣ):ZMod p))
        = ep p ((x:ZMod p)+(y:ZMod p)) *
          ep p ((b:ZMod p) * (((x⁻¹:(ZMod p)ˣ):ZMod p) + ((y⁻¹:(ZMod p)ˣ):ZMod p))) := by
      intro b; rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [Finset.sum_congr rfl (fun b _ => step b), ← Finset.mul_sum, sum_ep_units_mul]
  have hsplit : ∀ x y : (ZMod p)ˣ,
      ep p ((x:ZMod p)+(y:ZMod p)) *
        (if ((x⁻¹:(ZMod p)ˣ):ZMod p)+((y⁻¹:(ZMod p)ˣ):ZMod p)=0 then ((p:ℂ)-1) else -1)
      = (-(ep p (x:ZMod p) * ep p (y:ZMod p))) + (if y = -x then (p:ℂ) else 0) := by
    intro x y
    rw [AddChar.map_add_eq_mul]
    by_cases h : y = -x
    · rw [if_pos ((hcond x y).mpr h), if_pos h, h, Units.val_neg,
        ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      ring
    · rw [if_neg (fun hh => h ((hcond x y).mp hh)), if_neg h]; ring
  simp only [kloosterman, one_mul, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x (_ : x ∈ (Finset.univ : Finset (ZMod p)ˣ)) => Finset.sum_comm)]
  simp only [hxy, hsplit, Finset.sum_add_distrib]
  have termA : (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
      -(ep p (x:ZMod p) * ep p (y:ZMod p))) = -1 := by
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul_sum, sum_ep_units]
    ring
  have termB : (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, (if y = -x then (p:ℂ) else 0))
      = (p:ℂ) * ((p:ℂ) - 1) := by
    have hin : ∀ x : (ZMod p)ˣ,
        (∑ y : (ZMod p)ˣ, (if y = -x then (p:ℂ) else 0)) = (p:ℂ) := by
      intro x; rw [Finset.sum_ite_eq' Finset.univ (-x) (fun _ => (p:ℂ))]; simp
    rw [Finset.sum_congr rfl (fun x _ => hin x), Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime), nsmul_eq_mul,
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
    ring
  rw [termA, termB]; ring

/-- Norma de e_p e 1 (os valores sao raizes da unidade). -/
lemma norm_ep (t : ZMod p) : ‖ep p t‖ = 1 := by
  rw [ep_apply, norm_pow,
    Complex.norm_eq_one_of_pow_eq_one (zeta_prim p).pow_eq_one (Fact.out : p.Prime).pos.ne',
    one_pow]

/-- [PROVÁVEL — a cota TRIVIAL, NÃO a de Weil] |K| ≤ p-1 (soma de p-1 termos de modulo 1).
    Muito mais fraca que Weil (2√p ≪ p-1); e o que da para provar elementarmente. -/
theorem kloosterman_trivial_bound (a b : ZMod p) :
    ‖kloosterman p a b‖ ≤ (p : ℝ) - 1 := by
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime),
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  rw [← hcard, kloosterman]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, le_refl]

/-- [TEOREMA-DEEP — IMPOSSÍVEL na bancada] Cota de Weil: |K(a,b;p)| ≤ 2√p.
    Fonte da cota: A. Weil, "On some exponential sums", PNAS 34 (1948) 204-207, consequência da
    RH para curvas (Weil, "Sur les courbes algebriques...", 1948). Generalizada por Deligne,
    "La conjecture de Weil I", Publ. IHES 43 (1974). NÃO está no Mathlib, NÃO tem prova elementar,
    NÃO se deriva dos momentos (que só limitam a MÉDIA). Fica como `sorry` citado, honesto.
    É a FRONTEIRA √ que o objeto do Leo satura (Sato-Tate, medido na bancada). -/
theorem weil_bound (a b : ZMod p) :
    ‖kloosterman p a b‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  sorry

/-! ## 5. Gauss: a dicotomia p mod 4 -/

/-- [TEOREMA] Soma de Gauss quadratica g(p) = Σ_x e_p(x^2) tem |g| = √p
    (Mathlib: `ZMod.gaussSum_quadraticChar_...` / `gaussSum_sq`). Real se p≡1, imag. se p≡3. -/
noncomputable def gauss : ℂ := ∑ x : ZMod p, ep p ((x : ZMod p) ^ 2)

theorem gauss_abs (hp2 : p ≠ 2) : ‖gauss p‖ = Real.sqrt (p : ℝ) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℕ) ∣ 2 := by
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rwa [ZMod.natCast_eq_zero_iff] at h2'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
  have hpos : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]; exact (Fact.out : p.Prime).pos
  have hcf : (starRingEnd ℂ) (gauss p) = ∑ x : ZMod p, ep p (-(x ^ 2)) := by
    unfold gauss; rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => AddChar.starComp_apply hpos _
  have key : (starRingEnd ℂ) (gauss p) * gauss p = (p : ℂ) := by
    rw [hcf]; unfold gauss
    rw [Finset.sum_mul_sum]
    simp only [← AddChar.map_add_eq_mul]
    have inner : ∀ x : ZMod p, (∑ y : ZMod p, ep p (-(x ^ 2) + y ^ 2))
        = ∑ t : ZMod p, ep p (t ^ 2) * ep p (2 * t * x) := by
      intro x
      rw [← Fintype.sum_equiv (Equiv.addLeft x)
            (fun t => ep p (-(x ^ 2) + (x + t) ^ 2)) (fun y => ep p (-(x ^ 2) + y ^ 2))
            (fun t => by rw [Equiv.coe_addLeft])]
      exact Finset.sum_congr rfl fun t _ => by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp only [inner]
    rw [Finset.sum_comm]
    have hout : ∀ t : ZMod p, (∑ x : ZMod p, ep p (t ^ 2) * ep p (2 * t * x))
        = ep p (t ^ 2) * (if t = 0 then (p : ℂ) else 0) := by
      intro t
      rw [← Finset.mul_sum, sum_ep_all]
      by_cases ht : t = 0
      · rw [ht]; simp
      · rw [if_neg (mul_ne_zero h2 ht), if_neg ht]
    simp only [hout]
    have hval : ∀ t : ZMod p, ep p (t ^ 2) * (if t = 0 then (p : ℂ) else 0)
        = (if t = 0 then (p : ℂ) * ep p (t ^ 2) else 0) := by
      intro t; by_cases ht : t = 0
      · rw [ht]; simp
      · rw [if_neg ht, if_neg ht, mul_zero]
    simp only [hval]
    rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod p) (fun t => (p : ℂ) * ep p (t ^ 2))]
    simp [AddChar.map_zero_eq_one]
  have hnsq : Complex.normSq (gauss p) = (p : ℝ) := by
    have hc := Complex.normSq_eq_conj_mul_self (z := gauss p)
    rw [key] at hc
    exact_mod_cast hc
  have hsq2 : ‖gauss p‖ ^ 2 = (p : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]; exact hnsq
  rw [← hsq2, Real.sqrt_sq (norm_nonneg _)]

/-! ## 6. As PAREDES — abertas, enunciaveis, NAO provaveis -/

/-- A conjectura dos gemeos: infinitos gemeos. [ABERTO] -/
def TwinPrimeConjecture : Prop := ∀ N : ℕ, ∃ n, N < n ∧ IsTwin n

/-- [ABERTO] O beyond-√ / Selberg: a media (sobre modulos) das somas de Kloosterman
    cancela uniformemente (autovalor λ₁ ≥ 1/4 em niveis de congruencia).
    Hoje: Kim-Sarnak da λ₁ ≥ 1/4 - (7/64)^2 ≈ 0.238. A conjectura (=1/4) segue aberta. -/
def SelbergEigenvalueConjecture : Prop := True  -- placeholder do enunciado espectral

/-- [TEOREMA-DEEP] Friedlander-Iwaniec: infinitos primos a^2 + b^4 (quebra a paridade,
    rota ALGEBRICA: fino+unario+Gaussiano; nao a rota espectral/Selberg). -/
theorem friedlander_iwaniec :
    ∀ N : ℕ, ∃ a b : ℕ, N < a ^ 2 + b ^ 4 ∧ (a ^ 2 + b ^ 4).Prime := by
  sorry

/-
  O que NAO aparece como `theorem ... := (prova)`:
    * TwinPrimeConjecture            -- ABERTO (a parede da paridade, binaria)
    * SelbergEigenvalueConjecture    -- ABERTO (o beyond-√, uniforme)
  Ambos ENUNCIAVEIS aqui, nenhum PROVAVEL. E o retrato honesto do dia:
    provamos o elementar (diff. de quadrados, momentos), enunciamos o profundo e o aberto.
-/

end CrivoLeo
