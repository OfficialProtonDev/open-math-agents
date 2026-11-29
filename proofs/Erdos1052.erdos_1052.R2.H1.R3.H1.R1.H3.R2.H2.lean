import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R2.H2 := by
  intro n _hn
  dsimp only
  intro _ha3 hrat
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let PR : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  let PS : ℚ := ∏ p ∈ S, (1 + (p : ℚ)⁻¹)
  have hPS_pos : 0 < PS := Finset.prod_pos fun _ _ => by positivity
  have hPR_ge1 : 1 ≤ PR :=
    Finset.one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)
  have hPR_pos : 0 < PR := lt_of_lt_of_le zero_lt_one hPR_ge1
  have hodd_pos : 0 < PR * PS := mul_pos hPR_pos hPS_pos
  have heven_gt1 : (1 : ℚ) < 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ :=
    lt_add_of_pos_right 1 (by positivity)
  have hmul_lt : PR * PS < ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (PR * PS) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right heven_gt1 hodd_pos
  change ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * PR * PS = 2 at hrat
  have hodd_lt2 : PR * PS < 2 := by
    rw [mul_assoc] at hrat
    linarith
  have hPS_lt2 : PS < 2 := by
    nlinarith [hPS_pos.le, hPR_ge1, hodd_lt2]
  have hquot : ∀ p ∈ S, 1 + (p : ℚ)⁻¹ = ((1 + p : ℕ) : ℚ) / (p : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    push_cast
    field_simp
    ring
  have hden_pos : 0 < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hPS_div : PS = (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) / (∏ p ∈ S, (p : ℚ)) := by
    dsimp [PS]
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib]
  have hcast_lt : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) < 2 * ∏ p ∈ S, (p : ℚ) := by
    rw [hPS_div, div_lt_iff₀ hden_pos] at hPS_lt2
    exact hPS_lt2
  have hlhs_cast : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) = ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) :=
    (Nat.cast_prod (fun p => 1 + p) S).symm
  have hrhs_cast : 2 * ∏ p ∈ S, (p : ℚ) = ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    rw [← Nat.cast_prod (fun p => p) S]
    push_cast
    rfl
  rw [hlhs_cast, hrhs_cast] at hcast_lt
  exact ⟨hodd_lt2, hPS_lt2, Nat.cast_lt.mp hcast_lt⟩
