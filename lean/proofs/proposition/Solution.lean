import Mathlib
import Target

open Polynomial Finset

--  Linearized maps -/

def lz {K : Type} [Field K] {m : ℕ} (a : Fin m → K) (x : K) : K :=
  ∑ j : Fin m, a j * x ^ (2 ^ j.val : ℕ)

noncomputable def lpoly {K : Type} [Field K] {m : ℕ} (a : Fin m → K) : K[X] :=
  ∑ j : Fin m, C (a j) * X ^ (2 ^ j.val : ℕ)

lemma lz_eq_eval {K : Type} [Field K] {m : ℕ} (a : Fin m → K) (x : K) :
    lz a x = (lpoly a).eval x := by
  simp [lz, lpoly, eval_finsetSum]

lemma two_pow_lt {m : ℕ} (j : Fin m) : 2 ^ j.val < 2 ^ m :=
  Nat.pow_lt_pow_right (by norm_num) j.isLt

lemma lpoly_natDegree_lt {K : Type} [Field K] {m : ℕ} (_hm : 1 ≤ m) (a : Fin m → K) :
    (lpoly a).natDegree < 2 ^ m := by
  have h : (lpoly a).natDegree ≤ 2 ^ m - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := two_pow_lt j
    omega
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

lemma lpoly_coeff {K : Type} [Field K] {m : ℕ} (a : Fin m → K) (i : Fin m) :
    (lpoly a).coeff (2 ^ i.val) = a i := by
  simp only [lpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have : (2 : ℕ) ^ i.val ≠ 2 ^ j.val := by
      intro h
      exact hji (Fin.ext (Nat.pow_right_injective (le_refl 2) h)).symm
    simp [this]
  · simp

lemma lz_injective_coeff {K : Type} [Field K] [Fintype K] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) : Function.Injective (lz (K := K) (m := m)) := by
  intro a b hab
  have hp : lpoly a = lpoly b := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro x
      rw [← lz_eq_eval, ← lz_eq_eval]
      exact congrFun hab x
    · rw [hcard]
      exact max_lt (lpoly_natDegree_lt hm a) (lpoly_natDegree_lt hm b)
  funext i
  rw [← lpoly_coeff a i, ← lpoly_coeff b i, hp]

lemma lz_add {K : Type} [Field K] [CharP K 2] {m : ℕ} (a : Fin m → K) (x y : K) :
    lz a (x + y) = lz a x + lz a y := by
  simp only [lz]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_pow_char_pow (p := 2), mul_add]

lemma lz_zero {K : Type} [Field K] {m : ℕ} (a : Fin m → K) : lz a 0 = 0 := by
  simp only [lz]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (by positivity), mul_zero]

def lzHom {K : Type} [Field K] [CharP K 2] {m : ℕ} (a : Fin m → K) : K →+ K where
  toFun := lz a
  map_zero' := lz_zero a
  map_add' := lz_add a

lemma exists_lz_of_addHom {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) (f : K →+ K) : ∃ a : Fin m → K, ∀ x, lz a x = f x := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  let : Module (ZMod 2) K := Algebra.toModule
  -- cardinality of additive homs
  let e1 : (K →+ K) ≃ (K →ₗ[ZMod 2] K) :=
    { toFun := AddMonoidHom.toZModLinearMap 2
      invFun := fun g => g.toAddMonoidHom
      left_inv := fun f => by ext; rfl
      right_inv := fun g => by ext; rfl }
  let bs := Module.finBasis (ZMod 2) K
  let e2 : (Fin (Module.finrank (ZMod 2) K) → K) ≃ (K →ₗ[ZMod 2] K) :=
    (bs.constr (ZMod 2)).toEquiv
  have hfr : Module.finrank (ZMod 2) K = m := by
    have h1 : Fintype.card K = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) K :=
      Module.card_eq_pow_finrank
    rw [ZMod.card, hcard] at h1
    exact (Nat.pow_right_injective (le_refl 2) h1).symm
  have hfin : Finite (K →+ K) :=
    Finite.of_injective (fun f : K →+ K => (f : K → K)) (fun f g h => by
      ext x; exact congrFun h x)
  have hcardAdd : Nat.card (K →+ K) = (2 ^ m) ^ m := by
    rw [Nat.card_congr e1, ← Nat.card_congr e2, Nat.card_fun, hfr, Nat.card_fin, Nat.card_eq_fintype_card, hcard]
  have hcardA : Nat.card (Fin m → K) = (2 ^ m) ^ m := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, hcard]
  have hinj : Function.Injective (lzHom (K := K) (m := m)) := by
    intro a b hab
    apply lz_injective_coeff hm hcard
    funext x
    exact DFunLike.congr_fun hab x
  have hsurj : Function.Surjective (lzHom (K := K) (m := m)) := by
    refine ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩).2
    rw [hcardA, hcardAdd]
  obtain ⟨a, ha⟩ := hsurj f
  exact ⟨a, fun x => DFunLike.congr_fun ha x⟩

lemma existsUnique_lz_of_addHom {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) (f : K →+ K) : ∃! a : Fin m → K, ∀ x, lz a x = f x := by
  obtain ⟨a, ha⟩ := exists_lz_of_addHom hm hcard f
  refine ⟨a, ha, fun b hb => lz_injective_coeff hm hcard ?_⟩
  funext x
  rw [hb x, ha x]

lemma lz_bijective_iff {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (a : Fin m → K) :
    (univ.image (lz a)).card = 2 ^ m ↔ Function.Bijective (lz a) := by
  rw [← hcard, ← Finset.card_univ (α := K), Finset.card_image_iff]
  constructor
  · intro h
    have hinj : Function.Injective (lz a) := fun x y hxy => h (mem_coe.mpr (mem_univ x)) (mem_coe.mpr (mem_univ y)) hxy
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  · intro h
    exact fun x _ y _ hxy => h.1 hxy

--  Gold map is bijective -/

lemma gold_coprime {m s : ℕ} (hodd : Odd m) (hcop : s.Coprime m) :
    (2 ^ s + 1).Coprime (2 ^ m - 1) := by
  have hd1 : Nat.gcd (2 ^ s + 1) (2 ^ m - 1) ∣ 2 ^ (2 * s) - 1 := by
    have h : 2 ^ (2 * s) - 1 = (2 ^ s - 1) * (2 ^ s + 1) := by
      have e : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
      zify
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ s * 2 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [e]
      push_cast [h1, h2]
      ring
    rw [h]
    exact Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) _
  have hd2 : Nat.gcd (2 ^ s + 1) (2 ^ m - 1) ∣ 2 ^ m - 1 := Nat.gcd_dvd_right _ _
  have hg : Nat.gcd (2 ^ s + 1) (2 ^ m - 1) ∣
      Nat.gcd (2 ^ (2 * s) - 1) (2 ^ m - 1) := Nat.dvd_gcd hd1 hd2
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hgcd : (2 * s).gcd m = 1 := by
    rw [Nat.Coprime.gcd_mul_left_cancel s (Nat.coprime_two_left.mpr hodd)]
    exact hcop
  rw [hgcd] at hg
  simpa [Nat.Coprime] using Nat.dvd_one.mp (by simpa using hg)

lemma pow_bijective_of_coprime {K : Type} [Field K] [Fintype K] {n : ℕ} (hn0 : n ≠ 0)
    (hn : n.Coprime (Fintype.card K - 1)) : Function.Bijective (fun x : K => x ^ n) := by
  have hinj : Function.Injective (fun x : K => x ^ n) := by
    intro x y hxy
    simp only at hxy
    by_cases hx : x = 0
    · subst hx
      by_cases hy : y = 0
      · exact hy.symm
      · exfalso
        rw [zero_pow hn0] at hxy
        exact hy ((pow_eq_zero_iff hn0).mp hxy.symm)
    · have hy : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hn0] at hxy
        exact hx ((pow_eq_zero_iff hn0).mp hxy)
      have hratio : (x * y⁻¹) ^ n = 1 := by
        rw [mul_pow, hxy, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hy)]
      let u : Kˣ := Units.mk0 (x * y⁻¹) (mul_ne_zero hx (inv_ne_zero hy))
      have hu : u ^ n = 1 := by
        ext
        simpa [u] using hratio
      have hord1 : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hu
      have hord2 : orderOf u ∣ Fintype.card K - 1 := by
        have := orderOf_dvd_natCard u
        rwa [Nat.card_units, Nat.card_eq_fintype_card] at this
      have hord : orderOf u = 1 := by
        have := Nat.dvd_gcd hord1 hord2
        rw [Nat.Coprime] at hn
        rw [hn] at this
        exact Nat.dvd_one.mp this
      have hu1 : u = 1 := orderOf_eq_one_iff.mp hord
      have hxy1 : x * y⁻¹ = 1 := by
        have := congrArg (fun z : Kˣ => (z : K)) hu1
        simpa [u] using this
      calc x = x * y⁻¹ * y := by field_simp
        _ = y := by rw [hxy1, one_mul]
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

--  Interpolation and derivative -/

noncomputable def interp {K : Type} [Field K] [Fintype K] (q : ℕ) (f : K → K) : K[X] :=
  ∑ y : K, C (f y) * (1 - (X - C y) ^ (q - 1))

lemma interp_eval {K : Type} [Field K] [Fintype K] {q : ℕ} (hq : q = Fintype.card K) (hq1 : 1 ≤ q - 1)
    (f : K → K) (x : K) : (interp q f).eval x = f x := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
  rw [Finset.sum_eq_single x]
  · rw [sub_self, zero_pow (by omega), sub_zero, mul_one]
  · intro y _ hyx
    have : (x - y) ^ (q - 1) = 1 := by
      rw [hq]
      exact FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr (Ne.symm hyx))
    rw [this, sub_self, mul_zero]
  · simp

lemma interp_natDegree_lt {K : Type} [Field K] [Fintype K] {q : ℕ} (hq : 2 ≤ q)
    (f : K → K) : (interp q f).natDegree < q := by
  have h : (interp q f).natDegree ≤ q - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro y _
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_one, natDegree_pow]
    have : (X - C y : K[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    have hq' : q - 1 + 1 = q := by omega
    calc (q - 1) * (X - C y : K[X]).natDegree ≤ (q - 1) * 1 := Nat.mul_le_mul_left _ this
      _ ≤ q - 1 := by omega
  omega

lemma eq_interp {K : Type} [Field K] [Fintype K] {q : ℕ} (hq : q = Fintype.card K) (hq2 : 2 ≤ q)
    (P : K[X]) (hP : P.natDegree < q) : P = interp q (fun x => P.eval x) := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro x
    rw [interp_eval hq (by omega)]
  · rw [← hq]
    exact max_lt hP (interp_natDegree_lt hq2 _)

lemma odd_cast_char_two {K : Type} [Field K] [CharP K 2] {n : ℕ} (hn : Odd n) : (n : K) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  rw [show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul, zero_add]

lemma derivative_interp_eval {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (hq : q = Fintype.card K) (hq2 : 2 ≤ q) (hqeven : Even q) (f : K → K) (x : K) :
    (interp q f).derivative.eval x = ∑ y : K, f y * (x - y) ^ (q - 2) := by
  have hodd : Odd (q - 1) := by
    obtain ⟨k, hk⟩ := hqeven
    exact ⟨k - 1, by omega⟩
  have hc : ((q - 1 : ℕ) : K) = 1 := odd_cast_char_two hodd
  simp only [interp, derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [derivative_C_mul, derivative_sub, derivative_one, derivative_pow, derivative_sub,
    derivative_X, derivative_C]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, zero_sub, eval_neg, mul_one,
    sub_zero]
  rw [hc]
  have e : q - 1 - 1 = q - 2 := by omega
  rw [e]
  simp [CharTwo.neg_eq]

--  Row functionals and the derivative criterion -/

def inp {K : Type} [Field K] {m s : ℕ} (a : Fin m → K) (x : K) : K :=
  lz a x ^ (2 ^ s + 1 : ℕ)

def rw0 {K : Type} [Field K] [Fintype K] {m s : ℕ} (a : Fin m → K)
    (c : Sum K { z : K // z ≠ 0 }) (j : Fin m) : K :=
  match c with
  | Sum.inl x => ∑ y : K, inp (s := s) a y ^ (2 ^ j.val : ℕ) * (x - y) ^ (2 ^ m - 2)
  | Sum.inr z => z.val ^ (2 ^ j.val : ℕ)

def pair {K : Type} [Field K] {m : ℕ} (r b : Fin m → K) : K := ∑ j : Fin m, r j * b j

lemma pair_rw0_inl {K : Type} [Field K] [Fintype K] {m s : ℕ} (a b : Fin m → K) (x : K) :
    pair (rw0 (s := s) a (Sum.inl x)) b =
      ∑ y : K, lz b (inp (s := s) a y) * (x - y) ^ (2 ^ m - 2) := by
  simp only [pair, rw0, lz, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma pair_rw0_inr {K : Type} [Field K] [Fintype K] {m s : ℕ} (a b : Fin m → K)
    (z : { z : K // z ≠ 0 }) : pair (rw0 (s := s) a (Sum.inr z)) b = lz b z.val := by
  simp [pair, rw0, lz, mul_comm]

lemma derivative_criterion {K : Type} [Field K] [Fintype K] [CharP K 2] {m s : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (hm : 2 ≤ m)
    (a b : Fin m → K) (P : K[X]) (hdeg : P.natDegree < 2 ^ m)
    (hP : ∀ x, P.eval x = lz b (inp (s := s) a x)) (x : K) :
    P.derivative.eval x = pair (rw0 (s := s) a (Sum.inl x)) b := by
  have hq : 2 ^ m = Fintype.card K := hcard.symm
  have hq2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hev : Even (2 ^ m) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  rw [eq_interp hq hq2 P hdeg, derivative_interp_eval hq hq2 hev, pair_rw0_inl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hP y]

--  Orthogonality count -/

noncomputable def dotL {K : Type} [Field K] {m : ℕ} (r : Fin m → K) : Module.Dual K (Fin m → K) where
  toFun b := pair r b
  map_add' b c := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' t b := by simp [pair, Finset.mul_sum, mul_left_comm]

lemma dotL_apply {K : Type} [Field K] {m : ℕ} (r b : Fin m → K) : dotL r b = pair r b := rfl

lemma dotL_injective {K : Type} [Field K] {m : ℕ} : Function.Injective (dotL (K := K) (m := m)) := by
  intro r r' h
  funext i
  have := DFunLike.congr_fun h (Pi.single i 1)
  simpa [dotL, pair, Pi.single_apply, Finset.sum_ite_eq'] using this

lemma dotL_add {K : Type} [Field K] {m : ℕ} (r r' : Fin m → K) : dotL (r + r') = dotL r + dotL r' := by
  ext b; simp [dotL, pair, add_mul, Finset.sum_add_distrib]

lemma dotL_smul {K : Type} [Field K] {m : ℕ} (t : K) (r : Fin m → K) : dotL (t • r) = t • dotL r := by
  ext b; simp [dotL, pair, Finset.mul_sum, mul_assoc]

noncomputable def dotLin {K : Type} [Field K] {m : ℕ} : (Fin m → K) →ₗ[K] Module.Dual K (Fin m → K) where
  toFun := dotL
  map_add' := dotL_add
  map_smul' := dotL_smul

lemma pair_zero_left {K : Type} [Field K] {m : ℕ} (b : Fin m → K) : pair 0 b = 0 := by simp [pair]
lemma pair_add_left {K : Type} [Field K] {m : ℕ} (u v b : Fin m → K) : pair (u + v) b = pair u b + pair v b := by
  simp [pair, add_mul, Finset.sum_add_distrib]
lemma pair_smul_left {K : Type} [Field K] {m : ℕ} (t : K) (u b : Fin m → K) : pair (t • u) b = t * pair u b := by
  simp [pair, Finset.mul_sum, mul_assoc]

lemma card_orthogonal {K : Type} [Field K] [Fintype K] [DecidableEq K] {m s : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (a : Fin m → K)
    (S : Finset (Sum K { z : K // z ≠ 0 })) :
    Nat.card { b : Fin m → K // ∀ c ∈ S, pair (rw0 (s := s) a c) b = 0 } =
      (2 ^ m) ^ (m - Module.finrank K (Submodule.span K (rw0 (s := s) a '' (S : Set _)))) := by
  let W : Submodule K (Fin m → K) := Submodule.span K (rw0 (s := s) a '' (S : Set _))
  let Φ : Submodule K (Module.Dual K (Fin m → K)) := W.map dotLin
  have hrange : LinearMap.range (dotLin.domRestrict W) = Φ := by
    ext φ
    simp [Φ, Submodule.mem_map]
  have hΦ : Module.finrank K Φ = Module.finrank K W := by
    rw [← hrange]
    have e := LinearEquiv.ofInjective (dotLin.domRestrict W) (by
      intro x y h
      have h' : dotLin (x : Fin m → K) = dotLin (y : Fin m → K) := congrArg (fun z => (z : Module.Dual K (Fin m → K))) h
      exact Subtype.ext (dotL_injective h'))
    exact (LinearEquiv.finrank_eq e).symm
  have hmem : ∀ b : Fin m → K, b ∈ Submodule.dualCoannihilator Φ ↔ ∀ c ∈ S, pair (rw0 (s := s) a c) b = 0 := by
    intro b
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro h c hc
      have : dotL (rw0 (s := s) a c) ∈ Φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨c, hc, rfl⟩)
      exact h _ this
    · intro h φ hφ
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hφ
      have hspan : ∀ w ∈ W, pair w b = 0 := by
        intro w hw
        refine Submodule.span_induction (p := fun w _ => pair w b = 0) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨c, hc, rfl⟩
          exact h c hc
        · exact pair_zero_left b
        · intro u v _ _ hu hv
          rw [pair_add_left, hu, hv, add_zero]
        · intro t u _ hu
          rw [pair_smul_left, hu, mul_zero]
      exact hspan w hw
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  have hV : Module.finrank K (Fin m → K) = m := by simp
  have hfr : Module.finrank K (Submodule.dualCoannihilator Φ) =
      m - Module.finrank K W := by
    rw [hV] at hdim
    omega
  have hcardann : Nat.card (Submodule.dualCoannihilator Φ) =
      Nat.card K ^ Module.finrank K (Submodule.dualCoannihilator Φ) :=
    Module.natCard_eq_pow_finrank
  rw [hfr, Nat.card_eq_fintype_card (α := K), hcard] at hcardann
  show Nat.card { b : Fin m → K // ∀ c ∈ S, pair (rw0 (s := s) a c) b = 0 } =
      (2 ^ m) ^ (m - Module.finrank K W)
  rw [← hcardann]
  exact Nat.card_congr ((Equiv.subtypeEquivRight hmem).symm)

--  Inclusion-exclusion -/

lemma lz_bijective_iff_nonzero {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (b : Fin m → K) : Function.Bijective (lz b) ↔ ∀ z : K, z ≠ 0 → lz b z ≠ 0 := by
  constructor
  · intro h z hz h0
    exact hz (h.1 (h0.trans (lz_zero b).symm))
  · intro h
    have hinj : Function.Injective (lz b) := by
      intro x y hxy
      by_contra hne
      have : lz b (x - y) = 0 := by
        have := lz_add b (x - y) y
        rw [sub_add_cancel] at this
        rw [hxy] at this
        have h2 : lz b y + lz b (x - y) = lz b y + 0 := by rw [add_zero, add_comm]; exact this.symm
        exact add_left_cancel h2
      exact h (x - y) (sub_ne_zero.mpr hne) this
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩

lemma inner_sum_eq {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {m s : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (a : Fin m → K) :
    (∑ S ∈ (univ : Finset (Sum K { z : K // z ≠ 0 })).powerset,
      (-1 : ℤ) ^ S.card * ((2 ^ m : ℕ) : ℤ) ^
        (m - Module.finrank K (Submodule.span K (rw0 (s := s) a '' (S : Set _))))) =
    ((univ : Finset (Fin m → K)).filter (fun b =>
      Function.Bijective (lz b) ∧ ∀ x : K, pair (rw0 (s := s) a (Sum.inl x)) b ≠ 0)).card := by
  classical
  have hpow : ∀ S : Finset (Sum K { z : K // z ≠ 0 }),
      ((2 ^ m : ℕ) : ℤ) ^ (m - Module.finrank K (Submodule.span K (rw0 (s := s) a '' (S : Set _)))) =
      (((univ : Finset (Fin m → K)).filter (fun b => ∀ c ∈ S, pair (rw0 (s := s) a c) b = 0)).card : ℤ) := by
    intro S
    have hc := card_orthogonal (s := s) hcard a S
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact_mod_cast hc.symm
  simp_rw [hpow]
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [mul_comm ((-1 : ℤ) ^ _) _, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsub : ∀ S : Finset (Sum K { z : K // z ≠ 0 }),
      (if ∀ c ∈ S, pair (rw0 (s := s) a c) b = 0 then (1 : ℤ) else 0) * (-1 : ℤ) ^ S.card =
      (if S ⊆ univ.filter (fun c => pair (rw0 (s := s) a c) b = 0) then (-1 : ℤ) ^ S.card else 0) := by
    intro S
    have hs : (∀ c ∈ S, pair (rw0 (s := s) a c) b = 0) ↔
        S ⊆ univ.filter (fun c => pair (rw0 (s := s) a c) b = 0) := by
      constructor
      · intro h c hc
        exact mem_filter.mpr ⟨mem_univ _, h c hc⟩
      · intro h c hc
        exact (mem_filter.mp (h hc)).2
    by_cases hS : ∀ c ∈ S, pair (rw0 (s := s) a c) b = 0
    · rw [ite_eq_left hS, ite_eq_left (hs.mp hS), one_mul]
    · rw [ite_eq_right hS, ite_eq_right (fun h => hS (hs.mpr h)), zero_mul]
  simp_rw [hsub]
  rw [← Finset.sum_filter]
  have hfilter : ((univ : Finset (Sum K { z : K // z ≠ 0 })).powerset.filter
      (fun S => S ⊆ univ.filter (fun c => pair (rw0 (s := s) a c) b = 0))) =
      (univ.filter (fun c => pair (rw0 (s := s) a c) b = 0)).powerset := by
    ext S
    simp [Finset.mem_powerset]
  rw [hfilter, Finset.sum_powerset_neg_one_pow_card]
  have hz : (univ.filter (fun c : Sum K { z : K // z ≠ 0 } => pair (rw0 (s := s) a c) b = 0) = ∅) ↔
      (Function.Bijective (lz b) ∧ ∀ x : K, pair (rw0 (s := s) a (Sum.inl x)) b ≠ 0) := by
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h
      constructor
      · rw [lz_bijective_iff_nonzero]
        intro z hz0 hp
        have := h (mem_univ (Sum.inr ⟨z, hz0⟩))
        rw [pair_rw0_inr] at this
        exact this hp
      · intro x hp
        exact h (mem_univ (Sum.inl x)) hp
    · rintro ⟨hb, hx⟩ c _
      cases c with
      | inl x => exact hx x
      | inr z =>
        rw [pair_rw0_inr]
        exact (lz_bijective_iff_nonzero b).mp hb z.val z.property
  simp [hz]

--  Coefficient representatives of additive maps -/

lemma lz_sub {K : Type} [Field K] [CharP K 2] {m : ℕ} (a : Fin m → K) (x y : K) :
    lz a (x - y) = lz a x - lz a y := by
  have h := lz_add a (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma lz_comp_add {K : Type} [Field K] [CharP K 2] {m : ℕ} (a a' : Fin m → K) (x y : K) :
    lz a (lz a' (x + y)) = lz a (lz a' x) + lz a (lz a' y) := by
  rw [lz_add, lz_add]

lemma exists_lz_comp {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) (a a' : Fin m → K) :
    ∃ c : Fin m → K, ∀ x, lz c x = lz a (lz a' x) := by
  let f : K →+ K :=
    { toFun := fun x => lz a (lz a' x)
      map_zero' := by simp [lz_zero]
      map_add' := fun x y => lz_comp_add a a' x y }
  exact exists_lz_of_addHom hm hcard f

lemma lz_bijective_comp {K : Type} [Field K] {m : ℕ} {a a' : Fin m → K}
    (ha : Function.Bijective (lz a)) (ha' : Function.Bijective (lz a')) :
    Function.Bijective (fun x => lz a (lz a' x)) := ha.comp ha'

noncomputable def invF {K : Type} [Field K] (f : K → K) : K → K := Function.invFun f

lemma invF_right {K : Type} [Field K] {f : K → K} (hf : Function.Bijective f) (x : K) :
    f (invF f x) = x := Function.rightInverse_invFun hf.2 x

lemma invF_left {K : Type} [Field K] {f : K → K} (hf : Function.Bijective f) (x : K) :
    invF f (f x) = x := Function.leftInverse_invFun hf.1 x

lemma invF_bijective {K : Type} [Field K] {f : K → K} (hf : Function.Bijective f) :
    Function.Bijective (invF f) := Function.bijective_iff_has_inverse.mpr ⟨f, invF_right hf, invF_left hf⟩

--  Fiber bijection with the stabilizer -/

lemma exists_inv_lz {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) (a : Fin m → K) (ha : Function.Bijective (lz a)) :
    ∃ a' : Fin m → K, (∀ x, lz a' (lz a x) = x) ∧ (∀ x, lz a (lz a' x) = x) ∧
      Function.Bijective (lz a') := by
  have hadd : ∀ x y, invF (lz a) (x + y) = invF (lz a) x + invF (lz a) y := by
    intro x y
    apply ha.1
    rw [invF_right ha, lz_add, invF_right ha, invF_right ha]
  let f : K →+ K :=
    { toFun := invF (lz a)
      map_zero' := by
        apply ha.1
        rw [invF_right ha, lz_zero]
      map_add' := hadd }
  obtain ⟨a', ha'⟩ := exists_lz_of_addHom hm hcard f
  have h1 : ∀ x, lz a' (lz a x) = x := by
    intro x
    rw [ha' ]
    exact invF_left ha x
  have h2 : ∀ x, lz a (lz a' x) = x := by
    intro x
    rw [ha']
    exact invF_right ha x
  refine ⟨a', h1, h2, ?_⟩
  exact Function.bijective_iff_has_inverse.mpr ⟨lz a, h2, h1⟩

def gold {K : Type} [Field K] (s : ℕ) (x : K) : K := x ^ (2 ^ s + 1 : ℕ)

lemma inp_eq {K : Type} [Field K] {m s : ℕ} (a : Fin m → K) (x : K) :
    inp (s := s) a x = gold s (lz a x) := rfl

lemma gold_bijective {K : Type} [Field K] [Fintype K] {m s : ℕ} (_hm : 2 ≤ m) (hodd : Odd m)
    (hcop : s.Coprime m) (hcard : Fintype.card K = 2 ^ m) : Function.Bijective (gold (K := K) s) := by
  apply pow_bijective_of_coprime (by positivity)
  rw [hcard]
  exact gold_coprime hodd hcop

lemma inp_bijective {K : Type} [Field K] [Fintype K] {m s : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (hcop : s.Coprime m) (hcard : Fintype.card K = 2 ^ m) (a : Fin m → K)
    (ha : Function.Bijective (lz a)) : Function.Bijective (inp (s := s) a) :=
  (gold_bijective hm hodd hcop hcard).comp ha

def IsStab {K : Type} [Field K] {m s : ℕ} (a : Fin m → K) : Prop :=
  Function.Bijective (lz a) ∧
    ∀ x y z : K, inp (s := s) a x + inp (s := s) a y = inp (s := s) a z →
      gold s x + gold s y = gold s z

lemma exists_poly {K : Type} [Field K] [Fintype K] {m s : ℕ} (hcard : Fintype.card K = 2 ^ m)
    (hm : 2 ≤ m) (a b : Fin m → K) :
    ∃ P : K[X], P.natDegree < 2 ^ m ∧ ∀ x, P.eval x = lz b (inp (s := s) a x) := by
  have hq2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨interp (2 ^ m) (fun x => lz b (inp (s := s) a x)), interp_natDegree_lt hq2 _, fun x => ?_⟩
  exact interp_eval hcard.symm (by omega) _ x

lemma poly_unique {K : Type} [Field K] [Fintype K] {m : ℕ} (hcard : Fintype.card K = 2 ^ m)
    (P Q : K[X]) (hP : P.natDegree < 2 ^ m) (hQ : Q.natDegree < 2 ^ m)
    (h : ∀ x, P.eval x = Q.eval x) : P = Q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id h
  rw [hcard]
  exact max_lt hP hQ

lemma fiber_card_eq_stab {K : Type} [Field K] [Fintype K] [CharP K 2] {m s : ℕ}
    (hm : 2 ≤ m) (hodd : Odd m) (hcop : s.Coprime m) (hcard : Fintype.card K = 2 ^ m)
    (a0 b0 : Fin m → K) (P : K[X])
    (ha0 : Function.Bijective (lz a0)) (hb0 : Function.Bijective (lz b0))
    (hdeg : P.natDegree < 2 ^ m) (hP : ∀ x, P.eval x = lz b0 (inp (s := s) a0 x)) :
    Nat.card { ab : (Fin m → K) × (Fin m → K) //
      Function.Bijective (lz ab.1) ∧ Function.Bijective (lz ab.2) ∧
      P.natDegree < 2 ^ m ∧ ∀ x, P.eval x = lz ab.2 (inp (s := s) ab.1 x) } =
    Nat.card { a : Fin m → K // IsStab (s := s) a } := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨a0i, ha0i1, ha0i2, ha0ib⟩ := exists_inv_lz hm1 hcard a0 ha0
  let fwd : { ab : (Fin m → K) × (Fin m → K) //
      Function.Bijective (lz ab.1) ∧ Function.Bijective (lz ab.2) ∧
      P.natDegree < 2 ^ m ∧ ∀ x, P.eval x = lz ab.2 (inp (s := s) ab.1 x) } →
      { a : Fin m → K // IsStab (s := s) a } := fun ab =>
    let c := Classical.choose (exists_lz_comp hm1 hcard ab.1.1 a0i)
    ⟨c, by
      have hc : ∀ x, lz c x = lz ab.1.1 (lz a0i x) :=
        Classical.choose_spec (exists_lz_comp hm1 hcard ab.1.1 a0i)
      have hb := ab.2.2.2
      constructor
      · have : lz c = fun x => lz ab.1.1 (lz a0i x) := funext hc
        rw [this]
        exact ab.2.1.comp ha0ib
      · intro x y z hxyz
        have key : ∀ u, lz ab.1.2 (inp (s := s) c u) = lz b0 (gold s u) := by
          intro u
          obtain ⟨w, hw⟩ := ha0.2 u
          have hcw : lz c u = lz ab.1.1 w := by rw [hc, ← hw, ha0i1]
          have h1 : inp (s := s) c u = inp (s := s) ab.1.1 w := by simp only [inp_eq, hcw]
          have e1 := hb.2 w
          rw [hP w] at e1
          rw [h1, ← e1]
          simp only [inp_eq, hw]
        have := congrArg (lz ab.1.2) hxyz
        rw [lz_add] at this
        rw [key x, key y, key z] at this
        rw [← lz_add] at this
        exact hb0.1 this⟩
  refine Nat.card_congr (Equiv.ofBijective fwd ⟨?_, ?_⟩)
  · -- injective
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ heq
    have hc : ∀ x, lz (fwd ⟨(a, b), hab⟩).1 x = lz a (lz a0i x) :=
      Classical.choose_spec (exists_lz_comp hm1 hcard a a0i)
    have hc' : ∀ x, lz (fwd ⟨(a', b'), hab'⟩).1 x = lz a' (lz a0i x) :=
      Classical.choose_spec (exists_lz_comp hm1 hcard a' a0i)
    have hcc : (fwd ⟨(a, b), hab⟩).1 = (fwd ⟨(a', b'), hab'⟩).1 := congrArg Subtype.val heq
    have haa : a = a' := by
      apply lz_injective_coeff hm1 hcard
      funext w
      have e1 := hc (lz a0 w)
      have e2 := hc' (lz a0 w)
      rw [ha0i1] at e1 e2
      rw [← e1, ← e2, hcc]
    subst haa
    have hbb : b = b' := by
      apply lz_injective_coeff hm1 hcard
      funext v
      obtain ⟨x, hx⟩ := (inp_bijective hm hodd hcop hcard a hab.1).2 v
      have e1 := hab.2.2.2 x
      have e2 := hab'.2.2.2 x
      rw [← hx, ← e1, e2]
    subst hbb
    rfl
  · -- surjective
    rintro ⟨c, hcb, hcs⟩
    obtain ⟨a, ha⟩ := exists_lz_comp hm1 hcard c a0
    have hab : Function.Bijective (lz a) := by
      have : lz a = fun x => lz c (lz a0 x) := funext ha
      rw [this]
      exact hcb.comp ha0
    have hinpb : Function.Bijective (inp (s := s) c) := inp_bijective hm hodd hcop hcard c hcb
    let h : K → K := fun u => lz b0 (gold s (invF (inp (s := s) c) u))
    have hadd : ∀ x y, h (x + y) = h x + h y := by
      intro x y
      let u := invF (inp (s := s) c) x
      let v := invF (inp (s := s) c) y
      let w := invF (inp (s := s) c) (x + y)
      have hu : inp (s := s) c u = x := invF_right hinpb x
      have hv : inp (s := s) c v = y := invF_right hinpb y
      have hw : inp (s := s) c w = x + y := invF_right hinpb (x + y)
      have hst := hcs u v w (by rw [hu, hv, hw])
      show lz b0 (gold s w) = lz b0 (gold s u) + lz b0 (gold s v)
      rw [← lz_add, hst]
    let f : K →+ K :=
      { toFun := h
        map_zero' := by
          have := hadd 0 0
          rw [add_zero] at this
          have h2 : h 0 + h 0 = h 0 + 0 := by rw [add_zero]; exact this.symm
          exact add_left_cancel h2
        map_add' := hadd }
    obtain ⟨b, hb⟩ := exists_lz_of_addHom hm1 hcard f
    have hbb : Function.Bijective (lz b) := by
      have : lz b = h := funext hb
      rw [this]
      have hgold := gold_bijective hm hodd hcop hcard
      have hinv := invF_bijective hinpb
      exact (hb0.comp (hgold.comp hinv))
    have hrep : ∀ x, P.eval x = lz b (inp (s := s) a x) := by
      intro x
      rw [hP x, hb]
      show lz b0 (inp a0 x) = lz b0 (gold s (invF (inp c) (inp a x)))
      congr 2
      have hax : inp (s := s) a x = inp (s := s) c (lz a0 x) := by
        simp only [inp_eq, ha x]
      rw [hax, invF_left hinpb]
      rfl
    refine ⟨⟨(a, b), hab, hbb, hdeg, hrep⟩, ?_⟩
    apply Subtype.ext
    show Classical.choose (exists_lz_comp hm1 hcard a a0i) = c
    have hch := Classical.choose_spec (exists_lz_comp hm1 hcard a a0i)
    apply lz_injective_coeff hm1 hcard
    funext u
    rw [hch, ha, ha0i2]

--  Main theorem -/

theorem wishpool_solution : wishpool_target_prop := by
  intro K _ _ _ _ m s hm hodd hs hcop hcard
  dsimp only
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- derivative criterion
    intro a b P hrep
    obtain ⟨ha, hb, hdeg, hP⟩ := hrep
    have hdc : ∀ x, P.derivative.eval x = pair (rw0 (s := s) a (Sum.inl x)) b :=
      derivative_criterion (s := s) hcard hm a b P hdeg hP
    simp only [hdc]
    rfl
  · -- stabilizer positive
    have hid : ∀ x : K, lz (fun j : Fin m => if j.val = 0 then (1 : K) else 0) x = x := by
      intro x
      simp only [lz]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
      · simp
      · intro j _ hj
        have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [this]
      · simp
    have hmem : IsStab (s := s) (fun j : Fin m => if j.val = 0 then (1 : K) else 0) := by
      constructor
      · have : lz (fun j : Fin m => if j.val = 0 then (1 : K) else 0) = id := funext hid
        rw [this]
        exact Function.bijective_id
      · intro x y z h
        simp only [inp_eq, hid] at h
        exact h
    have : Nonempty { a : Fin m → K // IsStab (s := s) a } := ⟨⟨_, hmem⟩⟩
    exact Nat.card_pos_iff.mpr ⟨this, inferInstance⟩
  · -- counting
    classical
    -- weighted count equals the number of good pairs
    have hW : (∑ a : Fin m → K,
        if (univ.image (lz a)).card = 2 ^ m then
          ∑ S ∈ (univ : Finset (Sum K { z : K // z ≠ 0 })).powerset,
            (-1 : ℤ) ^ S.card * ((2 ^ m : ℕ) : ℤ) ^
              (m - Module.finrank K (Submodule.span K (rw0 (s := s) a '' (S : Set _))))
        else 0) =
        ((univ : Finset ((Fin m → K) × (Fin m → K))).filter (fun ab =>
          Function.Bijective (lz ab.1) ∧ Function.Bijective (lz ab.2) ∧
            ∀ x : K, pair (rw0 (s := s) ab.1 (Sum.inl x)) ab.2 ≠ 0)).card := by
      have step : ∀ a : Fin m → K,
          (if (univ.image (lz a)).card = 2 ^ m then
            ∑ S ∈ (univ : Finset (Sum K { z : K // z ≠ 0 })).powerset,
              (-1 : ℤ) ^ S.card * ((2 ^ m : ℕ) : ℤ) ^
                (m - Module.finrank K (Submodule.span K (rw0 (s := s) a '' (S : Set _))))
          else 0) =
          (((univ : Finset (Fin m → K)).filter (fun b =>
            Function.Bijective (lz a) ∧ Function.Bijective (lz b) ∧
              ∀ x : K, pair (rw0 (s := s) a (Sum.inl x)) b ≠ 0)).card : ℤ) := by
        intro a
        by_cases ha : Function.Bijective (lz a)
        · rw [ite_eq_left ((lz_bijective_iff hcard a).mpr ha), inner_sum_eq hcard a]
          congr 2
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha]
        · rw [ite_eq_right (fun h => ha ((lz_bijective_iff hcard a).mp h))]
          symm
          have he : ((univ : Finset (Fin m → K)).filter (fun b =>
            Function.Bijective (lz a) ∧ Function.Bijective (lz b) ∧
              ∀ x : K, pair (rw0 (s := s) a (Sum.inl x)) b ≠ 0)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro b _ h
            exact ha h.1
          rw [he]
          simp
      simp_rw [step]
      rw [← Nat.cast_sum]
      congr 1
      simp only [Finset.card_filter]
      rw [Fintype.sum_prod_type]
    convert hW.symm using 2
    all_goals (try (delta lz rw0 inp pair gold; rfl))
    -- relate good pairs to polynomials
    let Good := (univ : Finset ((Fin m → K) × (Fin m → K))).filter (fun ab =>
      Function.Bijective (lz ab.1) ∧ Function.Bijective (lz ab.2) ∧
        ∀ x : K, pair (rw0 (s := s) ab.1 (Sum.inl x)) ab.2 ≠ 0)
    let polyOf : (Fin m → K) × (Fin m → K) → K[X] :=
      fun ab => interp (2 ^ m) (fun x => lz ab.2 (inp (s := s) ab.1 x))
    have hq2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpoly_deg : ∀ ab, (polyOf ab).natDegree < 2 ^ m := fun ab => interp_natDegree_lt hq2 _
    have hpoly_eval : ∀ ab x, (polyOf ab).eval x = lz ab.2 (inp (s := s) ab.1 x) :=
      fun ab x => interp_eval hcard.symm (by omega) _ x
    let Cnt := (Good.image polyOf)
    have hcount : Nat.card { P : K[X] //
        (∃ a b : Fin m → K, Function.Bijective (lz a) ∧ Function.Bijective (lz b) ∧
          P.natDegree < 2 ^ m ∧ ∀ x, P.eval x = lz b (inp (s := s) a x)) ∧
        ∀ x : K, P.derivative.eval x ≠ 0 } = Cnt.card := by
      have hmem : ∀ P : K[X], P ∈ Cnt ↔
        (∃ a b : Fin m → K, Function.Bijective (lz a) ∧ Function.Bijective (lz b) ∧
          P.natDegree < 2 ^ m ∧ ∀ x, P.eval x = lz b (inp (s := s) a x)) ∧
        ∀ x : K, P.derivative.eval x ≠ 0 := by
        intro P
        constructor
        · intro hP
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hP
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hab
          refine ⟨⟨ab.1, ab.2, hab.1, hab.2.1, hpoly_deg ab, hpoly_eval ab⟩, ?_⟩
          intro x
          rw [derivative_criterion (s := s) hcard hm ab.1 ab.2 _ (hpoly_deg ab) (hpoly_eval ab)]
          exact hab.2.2 x
        · rintro ⟨⟨a, b, ha, hb, hdeg, hrep⟩, hder⟩
          refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
          · simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨ha, hb, fun x => ?_⟩
            have := (derivative_criterion (s := s) hcard hm a b P hdeg hrep x)
            rw [← this]
            exact hder x
          · apply poly_unique hcard _ _ (hpoly_deg _) hdeg
            intro x
            rw [hpoly_eval, ← hrep]
      rw [Nat.card_congr (Equiv.subtypeEquivRight hmem).symm, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    erw [hcount]
    -- fibers
    have hfib : ∀ P ∈ Cnt, (Good.filter (fun ab => polyOf ab = P)).card =
        Nat.card { a : Fin m → K // IsStab (s := s) a } := by
      intro P hP
      obtain ⟨ab0, hab0, hP0⟩ := Finset.mem_image.mp hP
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hab0
      have hrep0 : ∀ x, P.eval x = lz ab0.2 (inp (s := s) ab0.1 x) := by
        intro x; rw [← hP0, hpoly_eval]
      have hdegP : P.natDegree < 2 ^ m := by rw [← hP0]; exact hpoly_deg ab0
      have hfc := fiber_card_eq_stab (s := s) hm hodd hcop hcard ab0.1 ab0.2 P
        hab0.1 hab0.2.1 hdegP hrep0
      rw [← hfc, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext ab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hpoly⟩
        refine ⟨h1, h2, hdegP, fun x => ?_⟩
        rw [← hpoly, hpoly_eval]
      · rintro ⟨h1, h2, h3, h4⟩
        have hpoly : polyOf ab = P := by
          apply poly_unique hcard _ _ (hpoly_deg _) h3
          intro x
          rw [hpoly_eval, ← h4]
        refine ⟨⟨h1, h2, ?_⟩, hpoly⟩
        intro x
        have hdc := derivative_criterion (s := s) hcard hm ab.1 ab.2 P h3 h4 x
        -- derivative nonzero because P in Cnt
        have hder : P.derivative.eval x ≠ 0 := by
          obtain ⟨ab1, hab1, hP1⟩ := Finset.mem_image.mp hP
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hab1
          have hd := hab1.2.2 x
          rw [← hP1, derivative_criterion (s := s) hcard hm ab1.1 ab1.2 _ (hpoly_deg ab1) (hpoly_eval ab1)]
          exact hd
        rw [hdc] at hder
        exact hder
    have hsum : Good.card = ∑ P ∈ Cnt, (Good.filter (fun ab => polyOf ab = P)).card :=
      Finset.card_eq_sum_card_image polyOf Good
    have hconst : ∑ P ∈ Cnt, (Good.filter (fun ab => polyOf ab = P)).card =
        Cnt.card * Nat.card { a : Fin m → K // IsStab (s := s) a } := by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hG : Good.card = Cnt.card * Nat.card { a : Fin m → K // IsStab (s := s) a } := by
      rw [hsum, hconst]
    have hG' : ((Cnt.card * Nat.card { a : Fin m → K // IsStab (s := s) a } : ℕ) : ℤ) = (Good.card : ℤ) := by
      rw [hG]
    erw [← hG']
    push_cast
    rfl
