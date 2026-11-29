import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2.H1 := by
  intro n hn
  dsimp only
  intro hS4
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have h2dvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hm := (Finset.mem_filter.mp hp).1
    obtain ⟨hp2, hp1⟩ := (Finset.mem_filter.mp hp).2
    have hodd := (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hp2
    rw [hp1, pow_one, add_comm, ← even_iff_two_dvd]
    exact hodd.add_one
  have hSdvdProd : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => 1 + p ^ n.factorization p) hSsub
  have h2dvd2n : 2 ^ S.card ∣ 2 * n := hsum ▸ h2dvdS.trans hSdvdProd
  have ha3 : 3 ≤ n.factorization 2 := by
    have hfac := (Nat.factorization_le_iff_dvd (by positivity)
      (Nat.mul_ne_zero (by decide) hnpos.ne')).mpr h2dvd2n 2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hfac
    change S.card ≤ 1 + n.factorization 2 at hfac
    change 4 ≤ S.card at hS4
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hnpos.ne'
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem] at hratio
  have hdisj : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hunion : R ∪ S = n.primeFactors.erase 2 := by
    ext p
    simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases h1 : n.factorization p = 1 <;> tauto
  have hSprod : (∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hsplit : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 := by
    rw [← hunion, Finset.prod_union hdisj, hSprod, ← mul_assoc] at hratio
    exact hratio
  have hodd_nn : 0 ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hinv : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ ((2 : ℚ) ^ 3)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
  have heven : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    norm_num at hinv
    linarith
  have hmul := mul_le_mul_of_nonneg_right heven hodd_nn
  rw [mul_assoc] at hsplit
  have h16 : (16 / 9 : ℚ) ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := by
    linarith
  exact ⟨ha3, by rw [← mul_assoc] at hsplit; exact hsplit, h16⟩
