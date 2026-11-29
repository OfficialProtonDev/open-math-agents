import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

lemma coord_weights {x y z : ℝ} {A B D : ℝˣ} (hxy : x ≠ y)
    (hsum : (A : ℝ) + (B : ℝ) = 1) (hcomb : (A : ℝ) * x + (B : ℝ) * y = z)
    (hquot : D = B / A) :
    (A : ℝ) = (y - z) / (y - x) ∧ (B : ℝ) = (z - x) / (y - x) ∧
      (D : ℝ) = (z - x) / (y - z) := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hA : (A : ℝ) * (y - x) = y - z := by linear_combination y * hsum - hcomb
  have hB : (B : ℝ) * (y - x) = z - x := by linear_combination hcomb - x * hsum
  refine ⟨(eq_div_iff hne).mpr hA, (eq_div_iff hne).mpr hB, ?_⟩
  rw [hquot, Units.val_div_eq_div_val, ← hB, ← hA, mul_div_mul_right _ _ hne]

def H1 : Prop :=
  ∀ (V : Type) (U : Finset V) (bad : Finset V → Prop),
    (∀ E, bad E → E.Nonempty ∧ E.card ≤ 3) →
    (∀ M : Finset (Finset V), (M : Set (Finset V)).Pairwise Disjoint →
      (∀ E ∈ M, E ⊆ U ∧ bad E) → 6 * M.card ≤ U.card) →
    ∃ T ⊆ U, U.card ≤ 2 * T.card ∧ ∀ E ⊆ T, ¬ bad E

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
    (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T', e.1 ≠ e.2.1 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (T'.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)).card ≤ S.card

def H3 : Prop :=
  ∀ η₁ : ℝ, 0 < η₁ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S), ExplicitDisjoint F → η₁ * (S.card : ℝ) ^ 2 ≤ F.card →
      (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ F, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    let x₀ : S → ℝ := fun s => (s : ℝ²) 0
    ∃ U ⊆ F, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
      ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
        (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
          E = {(x, y, p), (x, q, z), (r, y, z)} ∧ (x, y, z) ∉ F ∧
          ((x₀ q - x₀ z) / (x₀ q - x₀ x)) * ((x₀ p - x₀ x) / (x₀ y - x₀ p)) /
            ((x₀ z - x₀ r) / (x₀ y - x₀ r)) ∉ K.image (fun u : ℝˣ => (u : ℝ))) →
        6 * M.card ≤ U.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3 η₀ hη₀
  obtain ⟨k, η, hη, N₀, hGeom⟩ := h3 (η₀ / 216) (by positivity)
  let N₁ : ℕ := max 1 (Nat.ceil (54 / η₀) + 1)
  refine ⟨k + 1, η / 2, by positivity, max N₀ N₁, ?_⟩
  intro S hN hcap T' hED hcard hInj hPts hcol a b d hBary
  let diag : S × S × S → Prop :=
    fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1
  let Td := T'.filter diag
  let F := T'.filter (fun e => ¬ diag e)
  have hsplit_nat : Td.card + F.card = T'.card :=
    Finset.card_filter_add_card_filter_not diag
  have hsplitR : (Td.card : ℝ) + (F.card : ℝ) = (T'.card : ℝ) := by exact_mod_cast hsplit_nat
  have hdR : 4 * (Td.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h2 S T' hInj (fun e he => ⟨(hPts e he).1, (hPts e he).2.2.2.2.2⟩)
  have hS1 : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hSge : 54 / η₀ ≤ (S.card : ℝ) := by
    have hc : 54 / η₀ ≤ (Nat.ceil (54 / η₀) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (54 / η₀) ≤ S.card :=
      (Nat.le_succ _).trans ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc.trans (by exact_mod_cast hle)
  have h54 : (54 : ℝ) ≤ η₀ * (S.card : ℝ) := by
    have := (div_le_iff₀ hη₀).mp hSge
    linarith
  have hFcard : (η₀ / 216) * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    have hlin : (S.card : ℝ) / 4 ≤ (η₀ / 216) * (S.card : ℝ) ^ 2 := by nlinarith
    linarith
  have hFsub : F ⊆ T' := Finset.filter_subset _ T'
  have hED_F : ExplicitDisjoint F :=
    ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hFsub h₁) (hFsub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₁ (hFsub h₁) (hFsub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₂ (hFsub h₁) (hFsub h₂)⟩
  have hline (e : S × S × S) (he : e ∈ F) :
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    obtain ⟨hs, hz, _⟩ := hBary e (hFsub he)
    have ha : 1 - (b e.2.1 e.2.2 : ℝ) = (a e.1 e.2.2 : ℝ) := by linarith
    simpa only [AffineMap.lineMap_apply_module, ha, hz] using
      AffineMap.lineMap_mem_affineSpan_pair (b e.2.1 e.2.2 : ℝ) (e.1 : ℝ²) (e.2.1 : ℝ²)
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨U, hUF, hUcard, K, hKcard, hMatch⟩ :=
    hGeom S ((le_max_left N₀ N₁).trans hN) hcap F hED_F hFcard
      (hInj.mono (Finset.coe_subset.mpr hFsub))
      (fun e he =>
        let p := hPts e (hFsub he)
        ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, (Finset.mem_filter.mp he).2,
          hline e he, p.2.2.2.2.2⟩)
      ⟨c, fun e he => hc e (hFsub he)⟩
  let x₀ : S → ℝ := fun s => (s : ℝ²) 0
  let ratio (x y z p q r : S) : ℝ :=
    ((x₀ q - x₀ z) / (x₀ q - x₀ x)) * ((x₀ p - x₀ x) / (x₀ y - x₀ p)) /
      ((x₀ z - x₀ r) / (x₀ y - x₀ r))
  let bad (E : Finset (S × S × S)) : Prop :=
    ∃ x y z p q r : S,
      E = {(x, y, p), (x, q, z), (r, y, z)} ∧ (x, y, z) ∉ F ∧
      ratio x y z p q r ∉ K.image (fun u : ℝˣ => (u : ℝ))
  have hbad_card (E : Finset (S × S × S)) (hE : bad E) : E.Nonempty ∧ E.card ≤ 3 := by
    obtain ⟨x, y, z, p, q, r, rfl, _, _⟩ := hE
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    calc
      ({(x, y, p), (x, q, z), (r, y, z)} : Finset (S × S × S)).card
        ≤ ({(x, q, z), (r, y, z)} : Finset (S × S × S)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({(r, y, z)} : Finset (S × S × S)).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  obtain ⟨T, hTU, hThalf, hTgood⟩ := h1 _ U bad hbad_card hMatch
  have hTF : T ⊆ F := hTU.trans hUF
  refine ⟨T, hTF.trans hFsub, ?_, insert 1 K,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hKcard 1), ?_⟩
  · have hcast : (U.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hThalf
    linarith
  · have hcoord (u v w : S) (h : (u, v, w) ∈ F) :
        (a u w : ℝ) = (x₀ v - x₀ w) / (x₀ v - x₀ u) ∧
        (b v w : ℝ) = (x₀ w - x₀ u) / (x₀ v - x₀ u) ∧
        (d u v : ℝ) = (x₀ w - x₀ u) / (x₀ v - x₀ w) := by
      obtain ⟨hs, hz, hd⟩ := hBary (u, v, w) (hFsub h)
      have hz0 : (a u w : ℝ) * x₀ u + (b v w : ℝ) * x₀ v = x₀ w := by
        simpa only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun pt : ℝ² => pt 0) hz
      exact coord_weights (hPts (u, v, w) (hFsub h)).2.2.2.1 hs hz0 hd
    rintro x y z ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩
    by_cases horig : (x, y, z) ∈ F
    · have hd : d x y = b y z / a x z := (hBary (x, y, z) (hFsub horig)).2.2
      have hone : a x z * d x y / b y z = 1 := by
        rw [hd, mul_div_cancel, div_self']
      exact hone ▸ Finset.mem_insert_self 1 K
    · apply Finset.mem_insert_of_mem
      by_contra hout
      have hval : ((a x z * d x y / b y z : ℝˣ) : ℝ) = ratio x y z p q r := by
        rw [Units.val_div_eq_div_val, Units.val_mul,
          (hcoord x q z (hTF hq)).1, (hcoord x y p (hTF hp)).2.2, (hcoord r y z (hTF hr)).2.1]
      have hnot_img : ratio x y z p q r ∉ K.image (fun u : ℝˣ => (u : ℝ)) := by
        intro himg
        obtain ⟨u, huK, hu_eq⟩ := Finset.mem_image.mp himg
        apply hout
        have hueq : a x z * d x y / b y z = u := Units.ext (hval.trans hu_eq.symm)
        exact hueq ▸ huK
      exact hTgood {(x, y, p), (x, q, z), (r, y, z)}
        (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          ⟨hp, hq, hr⟩)
        ⟨x, y, z, p, q, r, rfl, horig, hnot_img⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1
