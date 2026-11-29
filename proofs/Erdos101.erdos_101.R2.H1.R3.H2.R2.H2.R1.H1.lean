import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
import Mathlib

open EuclideanGeometry
open scoped Classical

lemma vertical_line_mem {p₁ p₂ z : ℝ²} (hpne : p₁ ≠ p₂) (hp0 : p₁ 0 = p₂ 0) :
    z ∈ line[ℝ, p₁, p₂] ↔ z 0 = p₁ 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0]
    ring
  · intro hz0
    have hp1 : p₁ 1 ≠ p₂ 1 := by
      intro h1
      apply hpne
      ext i
      fin_cases i
      · exact hp0
      · exact h1
    have hsub : p₂ 1 - p₁ 1 ≠ 0 := sub_ne_zero.mpr hp1.symm
    refine ⟨(z 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0, hz0]
      ring
    · simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H1 := by
  intro S T₁ hInj hPts
  let Tv := T₁.filter (fun e => (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0)
  let fib (e : S × S × S) : Finset ℝ² := S.filter (fun x => x 0 = (e.1 : ℝ²) 0)
  have hfib_card (e : S × S × S) (he : e ∈ Tv) : (fib e).card = 4 := by
    obtain ⟨heT, he0⟩ := Finset.mem_filter.mp he
    obtain ⟨hneS, hL4⟩ := hPts e heT
    have hpne : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := Subtype.coe_ne_coe.mpr hneS
    have hset : ((fib e : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp only [fib, Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe]
      rw [vertical_line_mem hpne he0, and_comm]
    have hncard : ((line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 :=
      hL4.2
    rw [← hset, Set.ncard_coe_finset] at hncard
    exact hncard
  have hcoord_inj : (Tv : Set (S × S × S)).InjOn (fun e => (e.1 : ℝ²) 0) := by
    intro e₁ he₁ e₂ he₂ hc
    dsimp only at hc
    obtain ⟨he₁T, he₁0⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂T, he₂0⟩ := Finset.mem_filter.mp he₂
    have hpne₁ : (e₁.1 : ℝ²) ≠ (e₁.2.1 : ℝ²) := Subtype.coe_ne_coe.mpr (hPts e₁ he₁T).1
    have hpne₂ : (e₂.1 : ℝ²) ≠ (e₂.2.1 : ℝ²) := Subtype.coe_ne_coe.mpr (hPts e₂ he₂T).1
    apply hInj he₁T he₂T
    apply SetLike.ext
    intro z
    rw [vertical_line_mem hpne₁ he₁0, vertical_line_mem hpne₂ he₂0, hc]
  have hdisj : (Tv : Set (S × S × S)).PairwiseDisjoint fib := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have hz₁0 := (Finset.mem_filter.mp hz₁).2
    have hz₂0 := (Finset.mem_filter.mp hz₂).2
    exact hcoord_inj he₁ he₂ (hz₁0.symm.trans hz₂0)
  have hsub : Tv.biUnion fib ⊆ S := by
    intro z hz
    obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hze).1
  calc
    4 * Tv.card = ∑ _e ∈ Tv, 4 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ Tv, (fib e).card := (Finset.sum_congr rfl fun e he => (hfib_card e he).symm)
    _ = (Tv.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
