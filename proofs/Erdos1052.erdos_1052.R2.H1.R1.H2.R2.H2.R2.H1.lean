import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2) k 3,
        Nat.pow_mod p 2 3, hp]
      norm_num
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
  · intro h hdvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hdvd
    rcases h with hp | ⟨hp, k, rfl⟩
    · have hpow : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, one_pow]
        norm_num
      omega
    · have hpow : p ^ (k + k) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod (p ^ 2) k 3, Nat.pow_mod p 2 3, hp]
        norm_num
      omega
