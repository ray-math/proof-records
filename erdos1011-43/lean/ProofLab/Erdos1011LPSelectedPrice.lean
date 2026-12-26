import ProofLab.Erdos1011LPTightPrice

/- Derive the semantic price inequality from an already chosen tight package.
   This permits preservation of P,R,J under a representative permutation. -/

theorem erdos1011_lp_price_of_selected_package
    {s ell alpha allow t : Nat} {E : Nat → Nat → Bool}
    {A B P : Finset (Finset (Fin s))} {R J : Finset (Fin s)}
    (hP : P ⊆ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha E).toFinset)
    (hprice : ∀ U' : Finset (Finset (Fin s)), P ⊆ U' →
      U' ⊆ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha E).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hsurp : Erdos1011.supportSurplus A B ≤ Erdos1011.supportWeight P - Erdos1011.Packing.slack P B)
    (ht : t ≤ Erdos1011.Packing.slack P B + 1)
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (heallow : ell + (erdos1011CandPairs s ell).countP (fun e => E e.1 e.2) ≤ allow)
    (hcontra : allow < ell + (erdos1011CandPairs s ell).countP (fun e => E e.1 e.2)
      + Erdos1011.supportSurplus A B) :
    ∀ a b : Nat,
        2 * (allow : Int) + 2 * (t : Int) ≤
        (erdos1011Weight16 (erdos1011Encode s J) *
          (b + a * erdos1011Weight16
           (erdos1011Outside (erdos1011Encode s R) (erdos1011Encode s J))) : Int) +
        ((erdos1011CapUniverse s ell alpha).map (fun I =>
          (erdos1011Residue (erdos1011Encode s R) (erdos1011Encode s J) a b I : Int) *
            (1 - erdos1011LPKilled s ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs s ell).countP
          (fun e => E e.1 e.2) : Int)) := by
  intro a b
  have hp := hprice _ hP le_rfl a b
  have hval := erdos1011_value_eq_row
    (u := erdos1011LPActualUniverse s ell alpha E)
    ((erdos1011_capUniverse_nodup s ell alpha).filter _)
    (fun I hI => by
      rw [erdos1011LPActualUniverse, List.mem_filter] at hI
      exact (erdos1011_mem_capUniverse hI.1).1)
    hw (erdos1011_encode_lt s R) (erdos1011_encode_lt s J) a b
  rw [erdos1011_decode_encode, erdos1011_decode_encode] at hval
  rw [hval, erdos1011_row_eq] at hp
  have hpint := Int.ofNat_le.mpr hp
  simp only [Nat.cast_mul, Nat.cast_add] at hpint
  rw [← erdos1011_sum_map_natCast_int, erdos1011LPActualUniverse,
    erdos1011_lp_actual_sum] at hpint
  omega


#print axioms erdos1011_lp_price_of_selected_package
