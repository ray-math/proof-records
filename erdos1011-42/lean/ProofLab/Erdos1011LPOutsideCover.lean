import ProofLab.Erdos1011LPTightPrice
import ProofLab.Erdos1011RainbowSlack

/- The B-members outside R form a covering family, and each contributes
   at least one unit of slack. No enumeration or graph search is trusted. -/

theorem erdos1011_lp_outside_family
    {s : Nat} {P B : Finset (Finset (Fin s))} {R : Finset (Fin s)}
    (hnonTight : ∀ K ∈ B, ¬ K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hcov : ∀ v : Fin s, ∃ K ∈ B, v ∈ K) :
    ∃ F : Finset (Finset (Fin s)),
      F ⊆ B ∧ (∀ K ∈ F, ¬ K ⊆ R) ∧
      (∀ v : Fin s, v ∉ R → ∃ K ∈ F, v ∈ K) ∧
      F.card ≤ Erdos1011.Packing.slack P B ∧
      (∀ c : Fin s → Fin 3, (∃ K ∈ B, Erdos1011Rainbow c K) →
        (∃ K ∈ F, Erdos1011Rainbow c K) ∨
        (∃ K ∈ B, K ⊆ R ∧ Erdos1011Rainbow c K)) ∧
      (R ≠ Finset.univ → 1 ≤ Erdos1011.Packing.slack P B) := by
  classical
  set F := B.filter (fun K => ¬ K ⊆ R)
  have hFB : F ⊆ B := Finset.filter_subset _ _
  have hcovF : ∀ v : Fin s, v ∉ R → ∃ K ∈ F, v ∈ K := by
    intro v hv
    obtain ⟨K,hKB,hvK⟩ := hcov v
    exact ⟨K,Finset.mem_filter.mpr ⟨hKB,fun hsub => hv (hsub hvK)⟩,hvK⟩
  have hcard : F.card ≤ Erdos1011.Packing.slack P B := by
    unfold Erdos1011.Packing.slack
    calc F.card = ∑ _K ∈ F, 1 := by simp
      _ ≤ ∑ K ∈ F, (Erdos1011.supportHits P K - K.card) := by
        apply Finset.sum_le_sum
        intro K hK
        have h := hnonTight K (Finset.mem_filter.mp hK).1
          (Finset.mem_filter.mp hK).2
        omega
      _ ≤ ∑ K ∈ B, (Erdos1011.supportHits P K - K.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg hFB (fun _ _ _ => Nat.zero_le _)
  refine ⟨F,hFB,fun K hK => (Finset.mem_filter.mp hK).2,hcovF,hcard,?_,?_⟩
  · intro c h
    obtain ⟨K,hKB,hcr⟩ := h
    by_cases hKR : K ⊆ R
    · exact Or.inr ⟨K,hKB,hKR,hcr⟩
    · exact Or.inl ⟨K,Finset.mem_filter.mpr ⟨hKB,hKR⟩,hcr⟩
  · intro hR
    have hv : ∃ v : Fin s, v ∉ R := by
      by_contra! h
      apply hR
      ext v
      simp [h v]
    obtain ⟨v,hv⟩ := hv
    obtain ⟨K,hKF,_⟩ := hcovF v hv
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨K,hKF⟩
    omega

theorem erdos1011_lp_mask_outside_iff {s K R : Nat}
    (hK : K < 2 ^ s) (hR : R < 2 ^ s) :
    K &&& ((2 ^ s - 1) ^^^ R) = 0 ↔
      erdos1011Decode s K ⊆ erdos1011Decode s R := by
  have h1 : K &&& ((2 ^ s - 1) ^^^ R) = 0 ↔ K &&& R = K := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Nat.testBit_and]
      by_cases hv : K.testBit v
      · have hbit : (K &&& ((2 ^ s - 1) ^^^ R)).testBit v = false := by
          rw [h]; simp
        rw [Nat.testBit_and, hv] at hbit
        simp only [Bool.true_and] at hbit
        by_cases hvs : v < s
        · have hfull : (2 ^ s - 1 : Nat).testBit v = true := by
            rw [Nat.testBit_two_pow_sub_one]
            simp [hvs]
          rw [Nat.testBit_xor, hfull] at hbit
          cases hRv : R.testBit v with
          | true => simp [hv]
          | false => simp [hRv] at hbit
        · have hKlt : K < 2 ^ v := hK.trans_le (Nat.pow_le_pow_right
            Nat.zero_lt_two (show s ≤ v by omega))
          rw [Nat.testBit_lt_two_pow hKlt] at hv
          exact absurd hv (by simp)
      · cases hKv : K.testBit v with
        | false => simp [hKv]
        | true => exact absurd hKv hv
    · intro h
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Nat.testBit_and]
      by_cases hv : K.testBit v
      · have hbit : (K &&& R).testBit v = true := by rw [h]; exact hv
        rw [Nat.testBit_and, hv] at hbit
        simp only [Bool.true_and] at hbit
        rw [Nat.testBit_xor, hbit]
        by_cases hvs : v < s
        · have hfull : (2 ^ s - 1 : Nat).testBit v = true := by
            rw [Nat.testBit_two_pow_sub_one]
            simp [hvs]
          simp [hv]
          exact hvs
        · have hRlt : R < 2 ^ v := hR.trans_le (Nat.pow_le_pow_right
            Nat.zero_lt_two (show s ≤ v by omega))
          rw [Nat.testBit_lt_two_pow hRlt] at hbit
          exact absurd hbit (by simp)
      · cases hKv : K.testBit v with
        | false => simp [hKv]
        | true => exact absurd hKv hv
  rw [h1, ← erdos1011_decode_subset_iff hK hR]

#print axioms erdos1011_lp_outside_family
#print axioms erdos1011_lp_mask_outside_iff
