import Target
import Mathlib

/-!
Strict decrease of the Miró-Roig–Tran coefficient sequence:
  c_n = ∑_{k=0}^n (-1)^k C(2n+2, k) (2n^2 - 1 - (2n-1)k)^{2n-1}.

Proof outline:
1. Express c_n via the absolutely convergent Laplace-Fourier integral
     I_n = ∫_{u > 0} (sin u)^{2n+2} / u^{2n} * cos((2n / (2n-1)) u) du,
   showing c_n = - (2n-1)^{2n-1} * (2n-1)! * (8 / π) * I_n.
   This identity is established directly by writing u^{-2n} = ((2n-1)!)^{-1} ∫_0^∞ t^{2n-1} e^{-tu} dt,
   applying Fubini's theorem, expanding (sin u)^{2n+2} cos(α u) into cosines, evaluating
   ∫_0^∞ e^{-tu} cos(β_k u) du = t / (t^2 + β_k^2), cancelling the polynomial part via
   vanishing of (2n+2)-th finite differences of degree < 2n+2, and integrating 1/(t^2 + β_k^2).
2. Bound I_n from above by 2/3 for all n ≥ 2 (splitting at u = 1).
3. Bound I_m from below by 25 / (108 * m * (m + 9)) for all m ≥ 9 (splitting at u = 1/√m and u = 5/4).
4. Compare the super-exponential prefactors to obtain c_{n+1} < c_n for all n ≥ 8,
   and verify n = 2, 3, 4, 5, 6, 7 directly.
-/

private def coeff355 (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sum fun k =>
    (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
      (2 * (n : ℤ) ^ 2 - 1 - (2 * (n : ℤ) - 1) * (k : ℤ)) ^ (2 * n - 1)

/-! Part 1: Alternating binomial finite differences -/

private lemma sum_alternating_choose_pow_zero :
    ∀ m d : ℕ, d < m →
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ d = 0 := by
  intro m
  induction m with
  | zero =>
    intro d hd
    omega
  | succ m ih =>
    intro d hd
    cases d with
    | zero =>
      simp only [pow_zero, mul_one]
      have h := add_pow (-1 : ℝ) 1 (m + 1)
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at h
      simpa [mul_comm] using h.symm
    | succ d =>
      have hshift :
          ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * (Nat.choose (m + 1) k : ℝ) * (k : ℝ) ^ (d + 1) =
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (d + 1) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hshift]
      have hterm : ∀ k : ℕ,
          (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (d + 1) =
            -((m + 1 : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((k : ℝ) + 1) ^ d)) := by
        intro k
        have hch : (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
        push_cast
        rw [pow_succ (-1 : ℝ) k, pow_succ ((k : ℝ) + 1) d]
        have hch' : (Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) =
            ((m : ℝ) + 1) * (Nat.choose m k : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hch
        linear_combination (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ d * (-hch')
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
      suffices h0 :
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((k : ℝ) + 1) ^ d = 0 by
        rw [h0, mul_zero, neg_zero]
      have hexp : ∀ k : ℕ,
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((k : ℝ) + 1) ^ d =
            ∑ j ∈ Finset.range (d + 1),
              (Nat.choose d j : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ j) := by
        intro k
        rw [add_pow (k : ℝ) 1 d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← Finset.mul_sum]
      have hjm : j < m := by
        have := Finset.mem_range.mp hj
        omega
      rw [ih j hjm, mul_zero]

private lemma sum_alternating_choose_affine_pow_zero (m d : ℕ) (hd : d < m) (a b : ℝ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (a + b * (k : ℝ)) ^ d = 0 := by
  have hexp : ∀ k : ℕ,
      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (a + b * (k : ℝ)) ^ d =
        ∑ j ∈ Finset.range (d + 1),
          (a ^ (d - j) * b ^ j * (Nat.choose d j : ℝ)) *
            ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ j) := by
    intro k
    rw [add_comm a (b * (k : ℝ)), add_pow (b * (k : ℝ)) a d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum]
  have hjm : j < m := by
    have := Finset.mem_range.mp hj
    omega
  rw [sum_alternating_choose_pow_zero m j hjm, mul_zero]

/-! Part 2: Trigonometric expansion of sin^(2n+2)(u) * cos(α u) -/

private lemma sin_pow_mul_cos_eq (n : ℕ) (α u : ℝ) :
    (Real.sin u) ^ (2 * n + 2) * Real.cos (α * u) =
      ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) *
        ∑ k ∈ Finset.range (2 * n + 3),
          (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) *
            Real.cos (((2 * n + 2 : ℝ) - 2 * (k : ℝ) - α) * u) := by
  have hsin : ((Real.sin u : ℂ)) =
      (Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-(u : ℂ) * Complex.I)) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    ring_nf
    rw [hI]
    ring
  have hpow : ((Real.sin u : ℂ)) ^ (2 * n + 2) =
      ((-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (2 * n + 2)) *
        ∑ k ∈ Finset.range (2 * n + 3),
          (-1 : ℂ) ^ k * (Nat.choose (2 * n + 2) k : ℂ) *
            Complex.exp ((((2 * n + 2 : ℝ) - 2 * (k : ℝ)) * u : ℝ) * Complex.I) := by
    rw [hsin, div_pow, mul_pow]
    have hIpow : (Complex.I : ℂ) ^ (2 * n + 2) = (-1 : ℂ) ^ (n + 1) := by
      have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
      rw [h2, pow_mul, Complex.I_sq]
    rw [hIpow]
    have hbin : (Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-(u : ℂ) * Complex.I)) ^ (2 * n + 2) =
        ∑ k ∈ Finset.range (2 * n + 3),
          (-1 : ℂ) ^ k * (Nat.choose (2 * n + 2) k : ℂ) *
            Complex.exp ((((2 * n + 2 : ℝ) - 2 * (k : ℝ)) * u : ℝ) * Complex.I) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ 2 * n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_mul :
          Complex.exp ((k : ℂ) * (-(u : ℂ) * Complex.I)) *
            Complex.exp (((2 * n + 2 - k : ℕ) : ℂ) * ((u : ℂ) * Complex.I)) =
          Complex.exp ((((2 * n + 2 : ℝ) - 2 * (k : ℝ)) * u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [Nat.cast_sub hk']
        push_cast
        ring
      calc (-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (-(u : ℂ) * Complex.I)) *
              Complex.exp (((2 * n + 2 - k : ℕ) : ℂ) * ((u : ℂ) * Complex.I)) *
              (Nat.choose (2 * n + 2) k : ℂ)
          = (-1 : ℂ) ^ k * (Nat.choose (2 * n + 2) k : ℂ) *
              (Complex.exp ((k : ℂ) * (-(u : ℂ) * Complex.I)) *
                Complex.exp (((2 * n + 2 - k : ℕ) : ℂ) * ((u : ℂ) * Complex.I))) := by ring
        _ = (-1 : ℂ) ^ k * (Nat.choose (2 * n + 2) k : ℂ) *
              Complex.exp ((((2 * n + 2 : ℝ) - 2 * (k : ℝ)) * u : ℝ) * Complex.I) := by
              rw [hexp_mul]
    rw [hbin]
    have hdiv : ∀ z : ℂ, z / ((2 : ℂ) ^ (2 * n + 2) * (-1 : ℂ) ^ (n + 1)) =
        ((-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (2 * n + 2)) * z := by
      intro z
      have h1 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      field_simp
      linear_combination z * (h1.symm)
    exact hdiv _
  have hmul := congrArg (fun z : ℂ => z * Complex.exp ((-(α * u) : ℝ) * Complex.I)) hpow
  have hre := congrArg Complex.re hmul
  have hlhs :
      (((Real.sin u : ℂ) ^ (2 * n + 2)) * Complex.exp ((-(α * u) : ℝ) * Complex.I)).re =
        (Real.sin u) ^ (2 * n + 2) * Real.cos (α * u) := by
    have h1 : ((Real.sin u : ℂ) ^ (2 * n + 2)) = (((Real.sin u) ^ (2 * n + 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hrhs :
      (((-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (2 * n + 2)) *
          (∑ k ∈ Finset.range (2 * n + 3),
            (-1 : ℂ) ^ k * (Nat.choose (2 * n + 2) k : ℂ) *
              Complex.exp ((((2 * n + 2 : ℝ) - 2 * (k : ℝ)) * u : ℝ) * Complex.I)) *
          Complex.exp ((-(α * u) : ℝ) * Complex.I)).re =
        ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) *
          ∑ k ∈ Finset.range (2 * n + 3),
            (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) *
              Real.cos (((2 * n + 2 : ℝ) - 2 * (k : ℝ) - α) * u) := by
    rw [mul_assoc, Finset.sum_mul]
    have hcoeff :
        ((-1 : ℂ) ^ (n + 1) / (2 : ℂ) ^ (2 * n + 2)) =
          ((((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    have harg :
        ((((2 * n + 2 : ℝ) - 2 * (k : ℝ)) * u : ℝ) : ℂ) * Complex.I +
            ((-(α * u) : ℝ) : ℂ) * Complex.I =
          ((((2 * n + 2 : ℝ) - 2 * (k : ℝ) - α) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have hck : (-1 : ℂ) ^ k * (Nat.choose (2 * n + 2) k : ℂ) =
        ((((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hck, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hlhs, hrhs] at hre
  exact hre

/-! Part 3: Elementary improper integrals on (0, ∞) -/

private lemma integrableOn_Ioi_pow_mul_exp (m : ℕ) {u : ℝ} (hu : 0 < u) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(t * u))) (Set.Ioi 0) := by
  have hcont_f : Continuous (fun t : ℝ => t ^ m * Real.exp (-(t * u))) := by fun_prop
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(t * u))) (Set.Ioc 0 1) :=
    hcont_f.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(t * u))) (Set.Ioi 1) := by
    let C : ℝ := ((m + 2).factorial : ℝ) / u ^ (m + 2)
    have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    refine hdom.mono' hcont_f.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le m) (Real.exp_pos _).le)]
    have hexp : (t * u) ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ Real.exp (t * u) :=
      Real.pow_div_factorial_le_exp (t * u) (mul_nonneg ht0.le hu.le) (m + 2)
    have hfac : (0 : ℝ) < ((m + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 : (t * u) ^ (m + 2) ≤ ((m + 2).factorial : ℝ) * Real.exp (t * u) := by
      have := (div_le_iff₀ hfac).mp hexp
      linarith
    rw [Real.exp_neg, Real.rpow_neg ht0.le, Real.rpow_two]
    simp only [C]
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    calc t ^ m * (t ^ 2 * u ^ (m + 2)) = (t * u) ^ (m + 2) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ ((m + 2).factorial : ℝ) * Real.exp (t * u) := h1
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hint1.union hint2

private lemma integral_Ioi_pow_mul_exp (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(t * u)) = (m.factorial : ℝ) / u ^ (m + 1) := by
  induction m with
  | zero =>
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-(x * u)) / u) (Real.exp (-(t * u))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -(x * u)) (-(1 * u)) t :=
        ((hasDerivAt_id t).mul_const u).neg
      have h2 := ((h1.exp).neg).div_const u
      convert h2 using 1
      field_simp [hu.ne']
    have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-(x * u)) / u) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x * u) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hu Filter.tendsto_id
      have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-(x * u))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      simpa using (h2.neg).div_const u
    have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t * u))) (Set.Ioi 0) := by
      simpa using integrableOn_Ioi_pow_mul_exp 0 hu
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul, zero_add, pow_one,
      zero_mul, neg_zero, Real.exp_zero, zero_sub, neg_div, neg_neg] at hres ⊢
    exact hres
  | succ m ih =>
    let F : ℝ → ℝ := fun t => -t ^ (m + 1) * Real.exp (-(t * u)) / u
    let F' : ℝ → ℝ := fun t =>
      t ^ (m + 1) * Real.exp (-(t * u)) - ((m + 1 : ℝ) / u) * (t ^ m * Real.exp (-(t * u)))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
      intro t _
      have hpow : HasDerivAt (fun x : ℝ => -(x ^ (m + 1))) (-(((m + 1 : ℕ) : ℝ) * t ^ m)) t :=
        (hasDerivAt_pow (m + 1) t).neg
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x * u))) (Real.exp (-(t * u)) * -(1 * u)) t :=
        (((hasDerivAt_id t).mul_const u).neg).exp
      have hdiv := (hpow.mul hexp).div_const u
      convert hdiv using 1
      simp only [F']
      push_cast
      field_simp [hu.ne']
      ring
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x * u) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hu Filter.tendsto_id
      have h2 : Filter.Tendsto (fun x : ℝ => (x * u) ^ (m + 1) * Real.exp (-(x * u))) Filter.atTop (nhds 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp h1
      have h3 : Filter.Tendsto (fun x : ℝ => -(1 / u ^ (m + 2)) * ((x * u) ^ (m + 1) * Real.exp (-(x * u))))
          Filter.atTop (nhds 0) := by
        simpa using h2.const_mul (-(1 / u ^ (m + 2)))
      refine h3.congr fun x => ?_
      simp only [F]
      rw [mul_pow]
      field_simp [hu.ne']
      ring
    have hint1 := integrableOn_Ioi_pow_mul_exp (m + 1) hu
    have hint2 := (integrableOn_Ioi_pow_mul_exp m hu).const_mul ((m + 1 : ℝ) / u)
    have hintF' : MeasureTheory.IntegrableOn F' (Set.Ioi 0) := hint1.sub hint2
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF' htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hres
    have hsub : ∫ t in Set.Ioi (0 : ℝ), F' t =
        (∫ t in Set.Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-(t * u))) -
          ((m + 1 : ℝ) / u) * ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(t * u)) := by
      rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
    rw [hsub] at hres
    have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-(t * u)) =
        ((m + 1 : ℝ) / u) * ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(t * u)) := sub_eq_zero.mp hres
    rw [heq, ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ u (m + 1)]
    field_simp [hu.ne']

private lemma integral_Ioi_exp_mul_cos {t : ℝ} (ht : 0 < t) (β : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(t * u)) * Real.cos (β * u) = t / (t ^ 2 + β ^ 2) := by
  have hden : 0 < t ^ 2 + β ^ 2 := by positivity
  let F : ℝ → ℝ := fun u =>
    Real.exp (-(t * u)) * (-t * Real.cos (β * u) + β * Real.sin (β * u)) / (t ^ 2 + β ^ 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(t * u)) * Real.cos (β * u)) u := by
    intro u _
    have hexp := (((hasDerivAt_id u).const_mul t).neg).exp
    have hcos := ((hasDerivAt_id u).const_mul β).cos
    have hsin := ((hasDerivAt_id u).const_mul β).sin
    have hcomb := (hcos.const_mul (-t)).add (hsin.const_mul β)
    have hdiv := (hexp.mul hcomb).div_const (t ^ 2 + β ^ 2)
    convert hdiv using 1
    · ext x
      simp only [F, id, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    · simp only [id, Pi.add_apply, Pi.neg_apply]
      field_simp [hden.ne']
      ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hbound : ∀ u : ℝ, ‖F u‖ ≤ ((|t| + |β|) / (t ^ 2 + β ^ 2)) * Real.exp (-(t * u)) := by
      intro u
      simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden, abs_of_pos (Real.exp_pos _)]
      have h1 : |-t * Real.cos (β * u) + β * Real.sin (β * u)| ≤ |t| + |β| := by
        calc |-t * Real.cos (β * u) + β * Real.sin (β * u)|
            ≤ |-t * Real.cos (β * u)| + |β * Real.sin (β * u)| := abs_add_le _ _
          _ = |t| * |Real.cos (β * u)| + |β| * |Real.sin (β * u)| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ |t| * 1 + |β| * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = |t| + |β| := by ring
      rw [div_mul_eq_mul_div, mul_comm (|t| + |β|)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hden.le
    have hzero : Filter.Tendsto (fun u : ℝ => ((|t| + |β|) / (t ^ 2 + β ^ 2)) * Real.exp (-(t * u)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ => t * u) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop ht Filter.tendsto_id
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      simpa using h2.const_mul ((|t| + |β|) / (t ^ 2 + β ^ 2))
    exact squeeze_zero_norm hbound hzero
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(t * u)) * Real.cos (β * u)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(u * t))) (Set.Ioi 0) := by
      simpa using integrableOn_Ioi_pow_mul_exp 0 ht
    refine hdom.mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm u t]
    calc Real.exp (-(t * u)) * |Real.cos (β * u)|
        ≤ Real.exp (-(t * u)) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-(t * u)) := mul_one _
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = -(t / (t ^ 2 + β ^ 2)) := by
    simp [F, neg_div]
  rw [hF0] at hres
  linarith

private lemma integrableOn_Ioi_inv_sq_add_sq {β : ℝ} (hβ : β ≠ 0) :
    MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + β ^ 2)) (Set.Ioi 0) := by
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hden_ne : ∀ t : ℝ, t ^ 2 + β ^ 2 ≠ 0 := fun t => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) hβ2)
  have hcont_f : Continuous (fun t : ℝ => 1 / (t ^ 2 + β ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) hden_ne
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + β ^ 2)) (Set.Ioc 0 1) :=
    hcont_f.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + β ^ 2)) (Set.Ioi 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hdom.mono' hcont_f.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (add_pos_of_nonneg_of_pos (sq_nonneg t) hβ2).le),
      Real.rpow_neg ht0.le, Real.rpow_two, one_div]
    exact inv_anti₀ (sq_pos_of_pos ht0) (le_add_of_nonneg_right hβ2.le)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hint1.union hint2

private lemma integral_Ioi_inv_sq_add_sq {β : ℝ} (hβ : β ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), 1 / (t ^ 2 + β ^ 2) = Real.pi / (2 * |β|) := by
  have habs : 0 < |β| := abs_pos.mpr hβ
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => Real.arctan (x / |β|) / |β|) (1 / (t ^ 2 + β ^ 2)) t := by
    intro t _
    have h3 := (((hasDerivAt_id t).div_const |β|).arctan).div_const |β|
    convert h3 using 1
    · ext x; rfl
    · simp only [id]
      have hsq : |β| ^ 2 = β ^ 2 := sq_abs β
      have hden1 : 1 + (t / |β|) ^ 2 ≠ 0 := by positivity
      have hden2 : t ^ 2 + β ^ 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hβ))
      field_simp [habs.ne', hden1, hden2]
      rw [hsq]
      ring
  have htend : Filter.Tendsto (fun x : ℝ => Real.arctan (x / |β|) / |β|)
      Filter.atTop (nhds (Real.pi / (2 * |β|))) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x / |β|) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const habs Filter.tendsto_id
    have h2 : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h3 := (h2.comp h1).div_const |β|
    simpa [div_div, mul_comm] using h3
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_inv_sq_add_sq hβ) htend
  simpa using hres

/-! Part 4: Polynomial division identity -/

private lemma poly_div_sq (n : ℕ) (t β : ℝ) (hden : t ^ 2 + β ^ 2 ≠ 0) :
    t ^ (2 * n) / (t ^ 2 + β ^ 2) =
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * β ^ (2 * j) * t ^ (2 * n - 2 - 2 * j)) +
        (-1 : ℝ) ^ n * β ^ (2 * n) / (t ^ 2 + β ^ 2) := by
  rw [div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 :
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * β ^ (2 * j) * t ^ (2 * (n + 1) - 2 - 2 * j) =
          t ^ 2 * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * β ^ (2 * j) * t ^ (2 * n - 2 - 2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hexp : 2 * (n + 1) - 2 - 2 * j = 2 + (2 * n - 2 - 2 * j) := by omega
      rw [hexp, pow_add]
      ring
    have hlast : 2 * (n + 1) - 2 - 2 * n = 0 := by omega
    rw [h1, hlast, pow_zero, mul_one]
    have ih' : (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * β ^ (2 * j) * t ^ (2 * n - 2 - 2 * j)) *
        (t ^ 2 + β ^ 2) = t ^ (2 * n) - (-1 : ℝ) ^ n * β ^ (2 * n) := by
      linarith
    calc t ^ (2 * (n + 1)) = t ^ 2 * t ^ (2 * n) := by rw [← pow_add]; ring_nf
      _ = t ^ 2 * ((∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * β ^ (2 * j) * t ^ (2 * n - 2 - 2 * j)) *
            (t ^ 2 + β ^ 2) + (-1 : ℝ) ^ n * β ^ (2 * n)) := by rw [ih']; ring
      _ = (t ^ 2 * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * β ^ (2 * j) * t ^ (2 * n - 2 - 2 * j) +
            (-1 : ℝ) ^ n * β ^ (2 * n)) * (t ^ 2 + β ^ 2) +
            (-1 : ℝ) ^ (n + 1) * β ^ (2 * (n + 1)) := by
          rw [pow_succ (-1 : ℝ) n]
          have hβ : β ^ (2 * (n + 1)) = β ^ (2 * n) * β ^ 2 := by rw [← pow_add]; ring_nf
          rw [hβ]
          ring

/-! Part 5: Exact integral representation of coeff355 n -/

private noncomputable def mainIntegrand (n : ℕ) (u : ℝ) : ℝ :=
  (Real.sin u) ^ (2 * n + 2) / u ^ (2 * n) * Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)

private lemma integrableOn_mainIntegrand (n : ℕ) (hn : 2 ≤ n) :
    MeasureTheory.IntegrableOn (mainIntegrand n) (Set.Ioi 0) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (mainIntegrand n)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (mainIntegrand n) (Set.Ioi 0) := by
      unfold mainIntegrand
      refine ContinuousOn.mul ?_ (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      refine ContinuousOn.div ((Real.continuous_sin.pow _).continuousOn)
        ((continuous_pow _).continuousOn) ?_
      intro u hu
      exact pow_ne_zero _ (ne_of_gt hu)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hint1 : MeasureTheory.IntegrableOn (mainIntegrand n) (Set.Ioc 0 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ 2) (Set.Ioc 0 1) :=
      (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hdom.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    unfold mainIntegrand
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hu0]
    have hsin : |Real.sin u| ≤ u := by
      simpa [abs_of_pos hu0] using Real.abs_sin_le_abs (x := u)
    have hcos : |Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.sin u| ^ (2 * n + 2) / u ^ (2 * n) * |Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)|
        ≤ u ^ (2 * n + 2) / u ^ (2 * n) * 1 := by gcongr
      _ = u ^ 2 := by
          rw [mul_one, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0.ne')]
  have hint2 : MeasureTheory.IntegrableOn (mainIntegrand n) (Set.Ioi 1) := by
    have hlt : -((2 * n : ℕ) : ℝ) < -1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-((2 * n : ℕ) : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt hlt zero_lt_one
    refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    unfold mainIntegrand
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hu0]
    have hsin : |Real.sin u| ^ (2 * n + 2) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)
    have hcos : |Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)| ≤ 1 := Real.abs_cos_le_one _
    have hrpow : u ^ (-((2 * n : ℕ) : ℝ)) = 1 / u ^ (2 * n) := by
      rw [Real.rpow_neg hu0.le, Real.rpow_natCast, one_div]
    rw [hrpow]
    calc |Real.sin u| ^ (2 * n + 2) / u ^ (2 * n) * |Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)|
        ≤ 1 / u ^ (2 * n) * 1 := by gcongr
      _ = 1 / u ^ (2 * n) := mul_one _
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hint1.union hint2

private lemma coeff355_eq_integral (n : ℕ) (hn : 2 ≤ n) :
    (coeff355 n : ℝ) =
      -((2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) * (8 / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u) := by
  let α : ℝ := 2 * (n : ℝ) / (2 * (n : ℝ) - 1)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n1_ne : (2 * (n : ℝ) - 1) ≠ 0 := h2n1_pos.ne'
  have h2n_eq : (2 * n - 1) + 1 = 2 * n := by omega
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u t =>
    t ^ (2 * n - 1) * Real.exp (-(t * u)) * ((Real.sin u) ^ (2 * n + 2) * Real.cos (α * u))
  have hF_int : MeasureTheory.Integrable (Function.uncurry F) (μ.prod μ) := by
    have hcont : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      fun_prop
    rw [MeasureTheory.integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      show MeasureTheory.Integrable (fun t => F u t) μ
      exact (integrableOn_Ioi_pow_mul_exp (2 * n - 1) hu).mul_const _
    · have hnorm_eq : ∀ᵐ u ∂μ,
          (∫ t, ‖F u t‖ ∂μ) = ((2 * n - 1).factorial : ℝ) * ‖mainIntegrand n u‖ := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := Set.mem_Ioi.mp hu
        have h1' : ∫ t, ‖F u t‖ ∂μ =
            |((Real.sin u) ^ (2 * n + 2) * Real.cos (α * u))| *
              ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * n - 1) * Real.exp (-(t * u)) := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 ≤ t := le_of_lt ht
          simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 _),
            abs_of_pos (Real.exp_pos _)]
          ring
        rw [h1', integral_Ioi_pow_mul_exp (2 * n - 1) hu0, h2n_eq]
        unfold mainIntegrand
        simp only [α, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hu0]
        ring
      have hint_norm : MeasureTheory.Integrable
          (fun u => ((2 * n - 1).factorial : ℝ) * ‖mainIntegrand n u‖) μ :=
        (integrableOn_mainIntegrand n hn).norm.const_mul ((2 * n - 1).factorial : ℝ)
      exact hint_norm.congr (hnorm_eq.mono fun u hu => hu.symm)
  have hI_eq :
      ((2 * n - 1).factorial : ℝ) * ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u =
        ∫ u, (∫ t, F u t ∂μ) ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hinner : ∫ t, F u t ∂μ =
        ((Real.sin u) ^ (2 * n + 2) * Real.cos (α * u)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * n - 1) * Real.exp (-(t * u)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [F]; ring
    rw [hinner, integral_Ioi_pow_mul_exp (2 * n - 1) hu, h2n_eq]
    unfold mainIntegrand
    simp only [α]
    ring
  rw [MeasureTheory.integral_integral_swap hF_int] at hI_eq
  let β : ℕ → ℝ := fun k => (2 * n + 2 : ℝ) - 2 * (k : ℝ) - α
  have hβ_eq : ∀ k : ℕ,
      β k = 2 * (2 * (n : ℝ) ^ 2 - 1 - (2 * (n : ℝ) - 1) * (k : ℝ)) / (2 * (n : ℝ) - 1) := by
    intro k
    simp only [β, α]
    field_simp [h2n1_ne]
    ring
  have hβ_ne : ∀ k : ℕ, β k ≠ 0 := by
    intro k
    rw [hβ_eq k]
    intro h0
    have hnum : (2 * (n : ℝ) ^ 2 - 1 - (2 * (n : ℝ) - 1) * (k : ℝ)) = 0 := by
      have := (div_eq_zero_iff.mp h0).resolve_right h2n1_ne
      linarith
    have hint : (2 * (n : ℤ) ^ 2 - 1 - (2 * (n : ℤ) - 1) * (k : ℤ)) = 0 := by
      exact_mod_cast hnum
    have hmod : (2 * (n : ℤ) - 1) ∣ (2 * (n : ℤ) ^ 2 - 1) := by
      refine ⟨k, ?_⟩
      linarith
    have hrem : 2 * (n : ℤ) ^ 2 - 1 = (2 * (n : ℤ) - 1) * (n : ℤ) + ((n : ℤ) - 1) := by ring
    rw [hrem] at hmod
    have hdiv : (2 * (n : ℤ) - 1) ∣ ((n : ℤ) - 1) := (dvd_add_right (dvd_mul_right _ _)).mp hmod
    have hpos : 0 < (n : ℤ) - 1 := by omega
    have hle := Int.le_of_dvd hpos hdiv
    omega
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ u, F u t ∂μ =
        ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * (-1 : ℝ) ^ n *
          ∑ k ∈ Finset.range (2 * n + 3),
            (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) / (t ^ 2 + (β k) ^ 2) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hF_u : ∀ u : ℝ, F u t =
        ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * t ^ (2 * n - 1) *
          ∑ k ∈ Finset.range (2 * n + 3),
            (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) *
              (Real.exp (-(t * u)) * Real.cos (β k * u)) := by
      intro u
      simp only [F, β]
      rw [sin_pow_mul_cos_eq n α u]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hterm_int : ∀ k ∈ Finset.range (2 * n + 3),
        MeasureTheory.IntegrableOn
          (fun u : ℝ => (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) *
            (Real.exp (-(t * u)) * Real.cos (β k * u)))
          (Set.Ioi 0) := by
      intro k _
      have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(u * t))) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp 0 ht0
      have hc : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(t * u)) * Real.cos (β k * u)) (Set.Ioi 0) := by
        refine hdom.mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm u t]
        calc Real.exp (-(t * u)) * |Real.cos (β k * u)|
            ≤ Real.exp (-(t * u)) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
          _ = Real.exp (-(t * u)) := mul_one _
      exact hc.const_mul _
    calc ∫ u, F u t ∂μ
        = ∫ u in Set.Ioi (0 : ℝ),
            ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * t ^ (2 * n - 1) *
              ∑ k ∈ Finset.range (2 * n + 3),
                (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) *
                  (Real.exp (-(t * u)) * Real.cos (β k * u)) := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => hF_u u
      _ = ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * t ^ (2 * n - 1) *
            ∑ k ∈ Finset.range (2 * n + 3),
              (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (t / (t ^ 2 + (β k) ^ 2)) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hterm_int]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_mul_cos ht0 (β k)]
      _ = ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) *
            ∑ k ∈ Finset.range (2 * n + 3),
              (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (t ^ (2 * n) / (t ^ 2 + (β k) ^ 2)) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            have htpow : t ^ (2 * n - 1) * t = t ^ (2 * n) := by
              rw [← pow_succ, h2n_eq]
            calc t ^ (2 * n - 1) * ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (t / (t ^ 2 + (β k) ^ 2)))
                = (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * ((t ^ (2 * n - 1) * t) / (t ^ 2 + (β k) ^ 2)) := by
                    ring
              _ = (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (t ^ (2 * n) / (t ^ 2 + (β k) ^ 2)) := by
                    rw [htpow]
      _ = ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * (-1 : ℝ) ^ n *
            ∑ k ∈ Finset.range (2 * n + 3),
              (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) / (t ^ 2 + (β k) ^ 2) := by
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            have hsplit : ∀ k : ℕ,
                (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (t ^ (2 * n) / (t ^ 2 + (β k) ^ 2)) =
                  (∑ j ∈ Finset.range n,
                    (-1 : ℝ) ^ j * t ^ (2 * n - 2 - 2 * j) *
                      ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * j))) +
                  (-1 : ℝ) ^ n *
                    ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) / (t ^ 2 + (β k) ^ 2)) := by
              intro k
              have hden : t ^ 2 + (β k) ^ 2 ≠ 0 := by positivity
              rw [poly_div_sq n t (β k) hden, mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun j _ => ?_; ring
              · ring
            rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
            have hpoly_zero :
                ∑ k ∈ Finset.range (2 * n + 3),
                  ∑ j ∈ Finset.range n,
                    (-1 : ℝ) ^ j * t ^ (2 * n - 2 - 2 * j) *
                      ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * j)) = 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [← Finset.mul_sum]
              have hdeg : 2 * j < 2 * n + 2 := by
                have := Finset.mem_range.mp hj
                omega
              have hz := sum_alternating_choose_affine_pow_zero (2 * n + 2) (2 * j) hdeg
                ((2 * n + 2 : ℝ) - α) (-2)
              have hβ_aff : ∀ k : ℕ, (2 * n + 2 : ℝ) - α + (-2 : ℝ) * (k : ℝ) = β k := by
                intro k; simp only [β]; ring
              simp_rw [hβ_aff] at hz
              rw [hz, mul_zero]
            rw [hpoly_zero, zero_add]
  have houter :
      ∫ t, (∫ u, F u t ∂μ) ∂μ =
        ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * (-1 : ℝ) ^ n *
          ∑ k ∈ Finset.range (2 * n + 3),
            (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) * (Real.pi / (2 * |β k|)) := by
    have hcongr : ∫ t, (∫ u, F u t ∂μ) ∂μ =
        ∫ t in Set.Ioi (0 : ℝ),
          ((-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (2 * n + 2)) * (-1 : ℝ) ^ n *
            ∑ k ∈ Finset.range (2 * n + 3),
              ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n)) *
                (1 / (t ^ 2 + (β k) ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hinner_t t ht]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hcongr, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_sq_add_sq (hβ_ne k)]
    · intro k _
      exact (integrableOn_Ioi_inv_sq_add_sq (hβ_ne k)).const_mul _
  rw [houter] at hI_eq
  have hsign_sum :
      ∑ k ∈ Finset.range (2 * n + 3),
        (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) / |β k| =
          2 * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1) := by
    have hpos : ∀ k : ℕ, k ≤ n → 0 < β k := by
      intro k hk
      rw [hβ_eq k]
      refine div_pos ?_ h2n1_pos
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hneg : ∀ k : ℕ, n + 1 ≤ k → β k < 0 := by
      intro k hk
      rw [hβ_eq k]
      refine div_neg_of_neg_of_pos ?_ h2n1_pos
      have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hzero_all :
        ∑ k ∈ Finset.range (2 * n + 3),
          (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1) = 0 := by
      have hz := sum_alternating_choose_affine_pow_zero (2 * n + 2) (2 * n - 1) (by omega)
        ((2 * n + 2 : ℝ) - α) (-2)
      have hβ_aff : ∀ k : ℕ, (2 * n + 2 : ℝ) - α + (-2 : ℝ) * (k : ℝ) = β k := by
        intro k; simp only [β]; ring
      simp_rw [hβ_aff] at hz
      exact hz
    have hterm_sgn : ∀ k : ℕ,
        (β k) ^ (2 * n) / |β k| =
          if k ≤ n then (β k) ^ (2 * n - 1) else -(β k) ^ (2 * n - 1) := by
      intro k
      have hpow : (β k) ^ (2 * n) = (β k) ^ (2 * n - 1) * β k := by
        rw [← pow_succ, h2n_eq]
      rw [hpow]
      split_ifs with hk
      · rw [abs_of_pos (hpos k hk), mul_div_cancel_right₀ _ (hpos k hk).ne']
      · have hlt := hneg k (by omega)
        rw [abs_of_neg hlt, mul_div_assoc, div_neg, div_self hlt.ne, mul_neg_one]
    have hadd_zero :
        (∑ k ∈ Finset.range (2 * n + 3),
          (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) / |β k|) +
        (∑ k ∈ Finset.range (2 * n + 3),
          (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1)) =
        2 * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1) := by
      rw [← Finset.sum_add_distrib]
      have hfilt :
          ∑ k ∈ Finset.range (2 * n + 3),
            ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) / |β k| +
             (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1)) =
          ∑ k ∈ Finset.range (2 * n + 3),
            if k ∈ Finset.range (n + 1) then
              2 * ((-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1))
            else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_div_assoc, hterm_sgn k]
        by_cases hk : k ≤ n
        · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          simp only [hk, hmem, ↓reduceIte]
          ring
        · have hmem : k ∉ Finset.range (n + 1) := by simp; omega
          simp only [hk, hmem, ↓reduceIte]
          ring
      rw [hfilt, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
      have hinter : Finset.range (2 * n + 3) ∩ Finset.range (n + 1) = Finset.range (n + 1) := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_range]
        omega
      rw [hinter, ← Finset.mul_sum]
    linarith
  have hβ_coeff :
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n - 1) =
      ((2 : ℝ) / (2 * (n : ℝ) - 1)) ^ (2 * n - 1) * (coeff355 n : ℝ) := by
    unfold coeff355
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hβ_eq k, mul_div_right_comm, mul_pow]
    ring
  have hsimpl :
      ∑ k ∈ Finset.range (2 * n + 3),
        (-1 : ℝ) ^ k * (Nat.choose (2 * n + 2) k : ℝ) * (β k) ^ (2 * n) * (Real.pi / (2 * |β k|)) =
      (Real.pi / 2) * (2 * (((2 : ℝ) / (2 * (n : ℝ) - 1)) ^ (2 * n - 1) * (coeff355 n : ℝ))) := by
    rw [← hβ_coeff, ← hsign_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsimpl] at hI_eq
  have hneg1 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add]
    have hodd : Odd (n + 1 + n) := ⟨n, by ring⟩
    exact hodd.neg_one_pow
  have hpow2 : (2 : ℝ) ^ (2 * n + 2) = 8 * (2 : ℝ) ^ (2 * n - 1) := by
    have : 2 * n + 2 = 3 + (2 * n - 1) := by omega
    rw [this, pow_add]
    norm_num
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2pow_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
  have h2n1_pow_ne : (2 * (n : ℝ) - 1) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ h2n1_ne
  have hI_eq' :
      ((2 * n - 1).factorial : ℝ) * ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u =
        -(Real.pi / (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))) * (coeff355 n : ℝ) := by
    rw [hI_eq, div_pow, hpow2]
    calc ((-1 : ℝ) ^ (n + 1) / (8 * (2 : ℝ) ^ (2 * n - 1))) * (-1 : ℝ) ^ n *
          (Real.pi / 2 * (2 * ((2 : ℝ) ^ (2 * n - 1) / (2 * (n : ℝ) - 1) ^ (2 * n - 1) * (coeff355 n : ℝ))))
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) *
          (Real.pi / (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))) * (coeff355 n : ℝ) := by
            field_simp [h2pow_ne, h2n1_pow_ne]
      _ = -(Real.pi / (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))) * (coeff355 n : ℝ) := by
            rw [hneg1]; ring
  have hmul_eq :
      (coeff355 n : ℝ) * Real.pi =
        -((2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) * 8 *
          ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u) := by
    have h1 := congrArg (fun x : ℝ => x * (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))) hI_eq'
    have h1' :
        ((2 * n - 1).factorial : ℝ) * (∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u) *
            (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1)) =
          -(Real.pi * (coeff355 n : ℝ)) := by
      have hden_ne : (8 : ℝ) * (2 * (n : ℝ) - 1) ^ (2 * n - 1) ≠ 0 :=
        mul_ne_zero (by norm_num) h2n1_pow_ne
      calc ((2 * n - 1).factorial : ℝ) * (∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u) *
              (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))
          = -(Real.pi / (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))) * (coeff355 n : ℝ) *
              (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1)) := h1
        _ = -(Real.pi / (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1)) *
              (8 * (2 * (n : ℝ) - 1) ^ (2 * n - 1))) * (coeff355 n : ℝ) := by ring
        _ = -(Real.pi * (coeff355 n : ℝ)) := by rw [div_mul_cancel₀ _ hden_ne]; ring
    linarith
  field_simp [hpi_ne]
  linarith

/-! Part 6: Elementary bounds on the integral -/

private lemma integral_mainIntegrand_le (n : ℕ) (hn : 2 ≤ n) :
    ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u ≤ 2 / 3 := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint := integrableOn_mainIntegrand n hn
  have hint1 : MeasureTheory.IntegrableOn (mainIntegrand n) (Set.Ioc 0 1) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : MeasureTheory.IntegrableOn (mainIntegrand n) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have hb1 : ∫ u in Set.Ioc (0 : ℝ) 1, mainIntegrand n u ≤ 1 / 3 := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ 2) (Set.Ioc 0 1) :=
      (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle : ∫ u in Set.Ioc (0 : ℝ) 1, mainIntegrand n u ≤ ∫ u in Set.Ioc (0 : ℝ) 1, u ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on hint1 hdom measurableSet_Ioc fun u hu => ?_
      have hu0 : 0 < u := hu.1
      unfold mainIntegrand
      calc (Real.sin u) ^ (2 * n + 2) / u ^ (2 * n) * Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)
          ≤ |(Real.sin u) ^ (2 * n + 2) / u ^ (2 * n) * Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)| :=
            le_abs_self _
        _ = |Real.sin u| ^ (2 * n + 2) / u ^ (2 * n) * |Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)| := by
            rw [abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hu0]
        _ ≤ u ^ (2 * n + 2) / u ^ (2 * n) * 1 := by
            have hsin : |Real.sin u| ≤ u := by
              simpa [abs_of_pos hu0] using Real.abs_sin_le_abs (x := u)
            gcongr
            exact Real.abs_cos_le_one _
        _ = u ^ 2 := by
            rw [mul_one, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0.ne')]
    have hval : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ 2 = 1 / 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      norm_num
    linarith
  have hb2 : ∫ u in Set.Ioi (1 : ℝ), mainIntegrand n u ≤ 1 / 3 := by
    have hlt : -((2 * n : ℕ) : ℝ) < -1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-((2 * n : ℕ) : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt hlt zero_lt_one
    have hle : ∫ u in Set.Ioi (1 : ℝ), mainIntegrand n u ≤
        ∫ u in Set.Ioi (1 : ℝ), u ^ (-((2 * n : ℕ) : ℝ)) := by
      refine MeasureTheory.setIntegral_mono_on hint2 hdom measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      unfold mainIntegrand
      have hrpow : u ^ (-((2 * n : ℕ) : ℝ)) = 1 / u ^ (2 * n) := by
        rw [Real.rpow_neg hu0.le, Real.rpow_natCast, one_div]
      rw [hrpow]
      calc (Real.sin u) ^ (2 * n + 2) / u ^ (2 * n) * Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)
          ≤ |(Real.sin u) ^ (2 * n + 2) / u ^ (2 * n) * Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)| :=
            le_abs_self _
        _ = |Real.sin u| ^ (2 * n + 2) / u ^ (2 * n) * |Real.cos ((2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * u)| := by
            rw [abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hu0]
        _ ≤ 1 / u ^ (2 * n) * 1 := by
            have hsin : |Real.sin u| ^ (2 * n + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)
            gcongr
            exact Real.abs_cos_le_one _
        _ = 1 / u ^ (2 * n) := mul_one _
    rw [integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow] at hle
    have h2n : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hval : -(1 : ℝ) / (-((2 * n : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
      push_cast
      have hden : (-(2 * (n : ℝ)) + 1) = -(2 * (n : ℝ) - 1) := by ring
      rw [hden, neg_div_neg_eq]
      exact one_div_le_one_div_of_le (by norm_num) h2n
    linarith
  linarith

private lemma tail_bound_nat (m : ℕ) (hm : 9 ≤ m) :
    108 * m * (m + 9) * 4 ^ (2 * m - 1) ≤ 25 * (2 * m - 1) * 5 ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
    rw [h1, pow_add 4, pow_add 5]
    have hmul : 108 * (m + 1) * (m + 1 + 9) * 4 ^ 2 ≤ 25 * (108 * m * (m + 9)) := by
      nlinarith
    calc 108 * (m + 1) * (m + 1 + 9) * (4 ^ (2 * m - 1) * 4 ^ 2)
        = (108 * (m + 1) * (m + 1 + 9) * 4 ^ 2) * 4 ^ (2 * m - 1) := by ring
      _ ≤ (25 * (108 * m * (m + 9))) * 4 ^ (2 * m - 1) := Nat.mul_le_mul_right _ hmul
      _ = 25 * (108 * m * (m + 9) * 4 ^ (2 * m - 1)) := by ring
      _ ≤ 25 * (25 * (2 * m - 1) * 5 ^ (2 * m - 1)) := Nat.mul_le_mul_left _ ih
      _ = 25 * (2 * m - 1) * (5 ^ (2 * m - 1) * 5 ^ 2) := by ring
      _ ≤ 25 * (2 * m - 1 + 2) * (5 ^ (2 * m - 1) * 5 ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

private lemma integral_mainIntegrand_ge (m : ℕ) (hm : 9 ≤ m) :
    25 / (108 * (m : ℝ) * ((m : ℝ) + 9)) ≤ ∫ u in Set.Ioi (0 : ℝ), mainIntegrand m u := by
  have hm2 : 2 ≤ m := by omega
  have hm_real : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  let b : ℝ := 1 / Real.sqrt (m : ℝ)
  have hb_pos : 0 < b := div_pos zero_lt_one (Real.sqrt_pos.mpr hm_pos)
  have hsqrt_ge : (3 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [this]
    exact Real.sqrt_le_sqrt hm_real
  have hb_le : b ≤ 1 / 3 := by
    simpa [b] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hsqrt_ge
  have hb_lt_a : b < 5 / 4 := by linarith
  have ha_pos : (0 : ℝ) < 5 / 4 := by norm_num
  have hint := integrableOn_mainIntegrand m hm2
  have hunion1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 (5 / 4) ∪ Set.Ioi (5 / 4) :=
    (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
  have hunion2 : Set.Ioc (0 : ℝ) (5 / 4) = Set.Ioc 0 b ∪ Set.Ioc b (5 / 4) :=
    (Set.Ioc_union_Ioc_eq_Ioc hb_pos.le hb_lt_a.le).symm
  have hint_0a : MeasureTheory.IntegrableOn (mainIntegrand m) (Set.Ioc 0 (5 / 4)) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint_a : MeasureTheory.IntegrableOn (mainIntegrand m) (Set.Ioi (5 / 4)) :=
    hint.mono_set (Set.Ioi_subset_Ioi ha_pos.le)
  have hint_0b : MeasureTheory.IntegrableOn (mainIntegrand m) (Set.Ioc 0 b) :=
    hint_0a.mono_set (Set.Ioc_subset_Ioc_right hb_lt_a.le)
  have hint_ba : MeasureTheory.IntegrableOn (mainIntegrand m) (Set.Ioc b (5 / 4)) :=
    hint_0a.mono_set (Set.Ioc_subset_Ioc_left hb_pos.le)
  rw [hunion1, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_0a hint_a]
  rw [hunion2, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_0b hint_ba]
  have hmid_nonneg : 0 ≤ ∫ u in Set.Ioc b (5 / 4), mainIntegrand m u := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 < u := lt_trans hb_pos hu.1
    unfold mainIntegrand
    refine mul_nonneg ?_ ?_
    · exact div_nonneg (Even.pow_nonneg ⟨m + 1, by ring⟩ _) (pow_nonneg hu0.le _)
    · refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u := by
          refine mul_nonneg (div_nonneg (by linarith) (by linarith)) hu0.le
        linarith [Real.pi_pos]
      · have hratio : 2 * (m : ℝ) / (2 * (m : ℝ) - 1) ≤ 6 / 5 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have h1 : (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u ≤ (6 / 5) * (5 / 4) :=
          mul_le_mul hratio hu.2 hu0.le (by norm_num)
        linarith [Real.pi_gt_three]
  have hmain_ge : 25 / (324 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤ ∫ u in Set.Ioc 0 b, mainIntegrand m u := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => (25 / 108 : ℝ) * u ^ 2) (Set.Ioc 0 b) :=
      ((continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle : ∫ u in Set.Ioc (0 : ℝ) b, (25 / 108 : ℝ) * u ^ 2 ≤
        ∫ u in Set.Ioc (0 : ℝ) b, mainIntegrand m u := by
      refine MeasureTheory.setIntegral_mono_on hdom hint_0b measurableSet_Ioc fun u hu => ?_
      have hu0 : 0 < u := hu.1
      have hub : u ≤ b := hu.2
      have hb_sq : b ^ 2 = 1 / (m : ℝ) := by
        simp only [b, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      have hu_sq : u ^ 2 ≤ 1 / (m : ℝ) := by
        calc u ^ 2 ≤ b ^ 2 := by nlinarith
          _ = 1 / (m : ℝ) := hb_sq
      have hsin_div : 1 - 1 / (6 * (m : ℝ)) ≤ Real.sin u / u := by
        have hgt := Real.sin_gt_sub_cube hu0
        rw [le_div_iff₀ hu0]
        have h1 : u ^ 3 / 6 ≤ u / (6 * (m : ℝ)) := by
          have : u ^ 2 / 6 ≤ 1 / (6 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have hu_sq' : u ^ 2 * (m : ℝ) ≤ 1 := by
              rwa [le_div_iff₀ hm_pos] at hu_sq
            linarith
          have := mul_le_mul_of_nonneg_left this hu0.le
          calc u ^ 3 / 6 = u * (u ^ 2 / 6) := by ring
            _ ≤ u * (1 / (6 * (m : ℝ))) := this
            _ = u / (6 * (m : ℝ)) := by ring
        have h2 : (1 - 1 / (6 * (m : ℝ))) * u = u - u / (6 * (m : ℝ)) := by ring
        linarith
      have hsin_div_nonneg : 0 ≤ 1 - 1 / (6 * (m : ℝ)) := by
        have : 1 / (6 * (m : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      have hbern : (2 / 3 : ℝ) ≤ (Real.sin u / u) ^ (2 * m) := by
        have h1 : (1 - 1 / (6 * (m : ℝ))) ^ (2 * m) ≤ (Real.sin u / u) ^ (2 * m) :=
          pow_le_pow_left₀ hsin_div_nonneg hsin_div (2 * m)
        have h2 : 1 - (2 * m : ℕ) * (1 / (6 * (m : ℝ))) ≤ (1 - 1 / (6 * (m : ℝ))) ^ (2 * m) := by
          have := one_add_mul_le_pow (a := -(1 / (6 * (m : ℝ)))) (by
            have : 1 / (6 * (m : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith) (2 * m)
          simpa [sub_eq_add_neg, mul_neg] using this
        have h3 : 1 - ((2 * m : ℕ) : ℝ) * (1 / (6 * (m : ℝ))) = 2 / 3 := by
          push_cast
          field_simp [hm_pos.ne']
          ring
        linarith
      have hsin2 : (25 / 36 : ℝ) * u ^ 2 ≤ (Real.sin u) ^ 2 := by
        have h1 : 5 / 6 ≤ Real.sin u / u := by
          have : 1 / (6 * (m : ℝ)) ≤ 1 / 6 := by
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have h2 : (5 / 6) * u ≤ Real.sin u := (le_div_iff₀ hu0).mp h1
        nlinarith
      have hcos : (1 / 2 : ℝ) ≤ Real.cos ((2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u)
        have hratio : 2 * (m : ℝ) / (2 * (m : ℝ) - 1) ≤ 6 / 5 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hu1 : u ≤ 1 / 3 := le_trans hub hb_le
        have harg : (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u ≤ 2 / 5 := by
          calc (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u ≤ (6 / 5) * (1 / 3) :=
                mul_le_mul hratio hu1 hu0.le (by norm_num)
            _ = 2 / 5 := by norm_num
        have harg0 : 0 ≤ (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u :=
          mul_nonneg (div_nonneg (by linarith) (by linarith)) hu0.le
        nlinarith
      unfold mainIntegrand
      have hrewrite : (Real.sin u) ^ (2 * m + 2) / u ^ (2 * m) =
          (Real.sin u / u) ^ (2 * m) * (Real.sin u) ^ 2 := by
        rw [div_pow, pow_add, mul_div_right_comm]
      rw [hrewrite]
      have hprod1 : (2 / 3 : ℝ) * ((25 / 36 : ℝ) * u ^ 2) ≤ (Real.sin u / u) ^ (2 * m) * (Real.sin u) ^ 2 :=
        mul_le_mul hbern hsin2 (by positivity) (by linarith)
      have hprod2 : ((2 / 3 : ℝ) * ((25 / 36 : ℝ) * u ^ 2)) * (1 / 2) ≤
          ((Real.sin u / u) ^ (2 * m) * (Real.sin u) ^ 2) *
            Real.cos ((2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u) :=
        mul_le_mul hprod1 hcos (by norm_num) (by positivity)
      linarith
    have hval : ∫ u in Set.Ioc (0 : ℝ) b, (25 / 108 : ℝ) * u ^ 2 =
        25 / (324 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hb_pos.le, integral_pow]
      have hb3 : b ^ 3 = 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        simp only [b, div_pow, one_pow]
        have hsq : (Real.sqrt (m : ℝ)) ^ 3 = (m : ℝ) * Real.sqrt (m : ℝ) := by
          rw [pow_succ, Real.sq_sqrt hm_pos.le]
        rw [hsq]
      rw [zero_pow (by norm_num), sub_zero, hb3]
      ring
    linarith
  have htail_ge : -((4 / 5 : ℝ) ^ (2 * m - 1) / (2 * (m : ℝ) - 1)) ≤
      ∫ u in Set.Ioi (5 / 4 : ℝ), mainIntegrand m u := by
    have hlt : -((2 * m : ℕ) : ℝ) < -1 := by
      push_cast; linarith
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => -(u ^ (-((2 * m : ℕ) : ℝ)))) (Set.Ioi (5 / 4)) :=
      (integrableOn_Ioi_rpow_of_lt hlt ha_pos).neg
    have hle : ∫ u in Set.Ioi (5 / 4 : ℝ), -(u ^ (-((2 * m : ℕ) : ℝ))) ≤
        ∫ u in Set.Ioi (5 / 4 : ℝ), mainIntegrand m u := by
      refine MeasureTheory.setIntegral_mono_on hdom hint_a measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := lt_trans ha_pos hu
      unfold mainIntegrand
      have hrpow : u ^ (-((2 * m : ℕ) : ℝ)) = 1 / u ^ (2 * m) := by
        rw [Real.rpow_neg hu0.le, Real.rpow_natCast, one_div]
      rw [hrpow]
      have habs : |(Real.sin u) ^ (2 * m + 2) / u ^ (2 * m) *
          Real.cos ((2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u)| ≤ 1 / u ^ (2 * m) := by
        rw [abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hu0]
        calc |Real.sin u| ^ (2 * m + 2) / u ^ (2 * m) *
              |Real.cos ((2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * u)|
            ≤ 1 / u ^ (2 * m) * 1 := by
              have hsin : |Real.sin u| ^ (2 * m + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)
              gcongr
              exact Real.abs_cos_le_one _
          _ = 1 / u ^ (2 * m) := mul_one _
      exact (abs_le.mp habs).1
    rw [MeasureTheory.integral_neg, integral_Ioi_rpow_of_lt hlt ha_pos] at hle
    have hval : -(-(5 / 4 : ℝ) ^ (-((2 * m : ℕ) : ℝ) + 1) / (-((2 * m : ℕ) : ℝ) + 1)) =
        -((4 / 5 : ℝ) ^ (2 * m - 1) / (2 * (m : ℝ) - 1)) := by
      have hexp : -((2 * m : ℕ) : ℝ) + 1 = -((2 * m - 1 : ℕ) : ℝ) := by
        have h1 : (2 * m - 1 : ℕ) + 1 = 2 * m := by omega
        have h2 : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast h1
        push_cast
        linarith
      rw [hexp, Real.rpow_neg ha_pos.le, Real.rpow_natCast, ← inv_pow]
      have hinv : ((5 / 4 : ℝ)⁻¹) = 4 / 5 := by norm_num
      rw [hinv]
      have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        have h1 : (2 * m - 1 : ℕ) + 1 = 2 * m := by omega
        have h2 : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast, neg_div, neg_neg, div_neg]
    linarith
  have hsqrt_ub : 6 * Real.sqrt (m : ℝ) ≤ (m : ℝ) + 9 := by
    have hsq := sq_nonneg (Real.sqrt (m : ℝ) - 3)
    have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    nlinarith
  have hhalf_main : 25 / (54 * (m : ℝ) * ((m : ℝ) + 9)) ≤
      25 / (324 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
    have h1 : 324 * (m : ℝ) * Real.sqrt (m : ℝ) ≤ 54 * (m : ℝ) * ((m : ℝ) + 9) := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
  have htail_le : (4 / 5 : ℝ) ^ (2 * m - 1) / (2 * (m : ℝ) - 1) ≤
      25 / (108 * (m : ℝ) * ((m : ℝ) + 9)) := by
    have hnat : (108 * (m : ℝ) * ((m : ℝ) + 9)) * (4 : ℝ) ^ (2 * m - 1) ≤
        25 * (2 * (m : ℝ) - 1) * (5 : ℝ) ^ (2 * m - 1) := by
      have h := tail_bound_nat m hm
      have h' : ((108 * m * (m + 9) * 4 ^ (2 * m - 1) : ℕ) : ℝ) ≤
          ((25 * (2 * m - 1) * 5 ^ (2 * m - 1) : ℕ) : ℝ) := by exact_mod_cast h
      have h2m1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        have h1 : (2 * m - 1 : ℕ) + 1 = 2 * m := by omega
        have h2 : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast h1
        linarith
      push_cast at h'
      rw [h2m1] at h'
      exact h'
    rw [div_pow, div_div, div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
    linarith
  have hdiff : 25 / (108 * (m : ℝ) * ((m : ℝ) + 9)) =
      25 / (54 * (m : ℝ) * ((m : ℝ) + 9)) - 25 / (108 * (m : ℝ) * ((m : ℝ) + 9)) := by
    field_simp
    ring
  linarith

/-! Part 7: Final comparison and small cases -/

private lemma coeff355_strict_dec_ge_8 (n : ℕ) (hn : 8 ≤ n) :
    coeff355 (n + 1) < coeff355 n := by
  suffices h : (coeff355 (n + 1) : ℝ) < (coeff355 n : ℝ) by exact_mod_cast h
  have hn2 : 2 ≤ n := by omega
  have hn1_2 : 2 ≤ n + 1 := by omega
  have hn1_9 : 9 ≤ n + 1 := by omega
  rw [coeff355_eq_integral (n + 1) hn1_2, coeff355_eq_integral n hn2]
  have hI_ub := integral_mainIntegrand_le n hn2
  have hI_lb := integral_mainIntegrand_ge (n + 1) hn1_9
  have h8pi : (0 : ℝ) < 8 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n1_succ : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
  have h2n1_nat : 2 * (n + 1) - 1 = (2 * n - 1) + 2 := by omega
  have hpow_le : (2 * (n : ℝ) - 1) ^ (2 * n - 1) * (2 * (n : ℝ) + 1) ^ 2 ≤
      (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) := by
    rw [h2n1_succ, h2n1_nat, pow_add]
    gcongr
    linarith
  have hfac_eq : ((2 * (n + 1) - 1).factorial : ℝ) =
      (2 * (n : ℝ) + 1) * (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
    rw [h2n1_nat, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (2 * n - 1) + 1 = 2 * n := by omega
    rw [h1]
    push_cast
    ring
  have hpref_pos : 0 < (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) :=
    mul_pos (pow_pos h2n1_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hpoly_ineq :
      (2 / 3 : ℝ) <
        ((2 * (n : ℝ) + 1) ^ 2 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)))) *
          (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))) := by
    have hn_r : (8 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have h1 : ((n : ℝ) + 1) * ((n : ℝ) + 1 + 9) ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (72 : ℝ) < 25 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ))) := by nlinarith
    have h3 : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  have hstep1 :
      (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u ≤
      (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) * (2 / 3) :=
    mul_le_mul_of_nonneg_left hI_ub hpref_pos.le
  have hstep2 :
      (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) * (2 / 3) <
      (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) * ((2 * (n + 1) - 1).factorial : ℝ) *
        (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))) := by
    have h1 :
        (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) * (2 / 3) <
        (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
          (((2 * (n : ℝ) + 1) ^ 2 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)))) *
            (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9)))) :=
      mul_lt_mul_of_pos_left hpoly_ineq hpref_pos
    have h2 :
        (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
          (((2 * (n : ℝ) + 1) ^ 2 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)))) *
            (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9)))) ≤
        (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) * ((2 * (n + 1) - 1).factorial : ℝ) *
          (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))) := by
      rw [hfac_eq]
      have hnonneg : 0 ≤ ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ)) *
          (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))) := by positivity
      calc (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
            (((2 * (n : ℝ) + 1) ^ 2 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)))) *
              (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))))
          = ((2 * (n : ℝ) - 1) ^ (2 * n - 1) * (2 * (n : ℝ) + 1) ^ 2) *
              (((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ)) *
                (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9)))) := by ring
        _ ≤ (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) *
              (((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ)) *
                (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9)))) :=
            mul_le_mul_of_nonneg_right hpow_le hnonneg
        _ = (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) *
              ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ)) *
              (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))) := by ring
    exact lt_of_lt_of_le h1 h2
  have hstep3 :
      (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) * ((2 * (n + 1) - 1).factorial : ℝ) *
        (25 / (108 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 9))) ≤
      (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) * ((2 * (n + 1) - 1).factorial : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ), mainIntegrand (n + 1) u := by
    refine mul_le_mul_of_nonneg_left hI_lb ?_
    rw [h2n1_succ]
    positivity
  have hlt :
      (2 * (n : ℝ) - 1) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ), mainIntegrand n u <
      (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (2 * (n + 1) - 1) * ((2 * (n + 1) - 1).factorial : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ), mainIntegrand (n + 1) u :=
    lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hstep3)
  have hlt' := mul_lt_mul_of_pos_right hlt h8pi
  linarith

private lemma coeff355_small (n : ℕ) (h2 : 2 ≤ n) (h7 : n ≤ 7) :
    coeff355 (n + 1) < coeff355 n := by
  interval_cases n <;> decide

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  change coeff355 (n + 1) < coeff355 n
  by_cases h8 : 8 ≤ n
  · exact coeff355_strict_dec_ge_8 n h8
  · exact coeff355_small n hn (by omega)
