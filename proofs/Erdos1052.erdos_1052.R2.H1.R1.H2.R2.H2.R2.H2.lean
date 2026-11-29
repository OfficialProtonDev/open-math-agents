import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2.H2 := by
  intro P e
  let F := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have hdvdF : 3 ^ F.card ∣ ∏ p ∈ F, (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨_, hpmod, k, hk⟩ := Finset.mem_filter.mp hp
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2) k 3,
        Nat.pow_mod p 2 3, hpmod]
      norm_num
    rw [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
  have hdvdP : 3 ^ F.card ∣ ∏ p ∈ P, (1 + p ^ e p) :=
    hdvdF.trans (Finset.prod_dvd_prod_of_subset F P (fun p => 1 + p ^ e p)
      (Finset.filter_subset _ P))
  have hprod_ne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac := (Nat.factorization_le_iff_dvd (by positivity) hprod_ne).mpr hdvdP 3
  rwa [Nat.prime_three.factorization_pow, Finsupp.single_eq_same] at hfac
