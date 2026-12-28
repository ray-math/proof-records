import ProofLab.Erdos1011S8EqPrice

/- General tight package and ordinary LP price inequality.
   At this stage the pulled graph families must already be embedded in the
   actual independent universe; cover/rainbow and graph conditions remain. -/

def erdos1011LPActualUniverse (s ell alpha : Nat) (E : Nat → Nat → Bool) :
    List Nat :=
  (erdos1011CapUniverse s ell alpha).filter
    (fun I => erdos1011LPKilled s ell E I = 0)

theorem erdos1011_lp_actual_sum (s ell R J a b : Nat)
    (E : Nat → Nat → Bool) (L : List Nat) :
    ((L.filter (fun I => erdos1011LPKilled s ell E I = 0)).map
      (fun I => (erdos1011Residue R J a b I : Int))).sum =
    (L.map (fun I => (erdos1011Residue R J a b I : Int) *
      (1 - erdos1011LPKilled s ell E I))).sum := by
  induction L with
  | nil => simp
  | cons I L ih =>
    by_cases hk : erdos1011LPKilled s ell E I = 0
    · simp only [List.filter_cons, List.map_cons, List.sum_cons]
      rw [if_pos (by simp [hk])]
      simp only [List.map_cons, List.sum_cons, ih, hk]
      ring
    · have hk1 : erdos1011LPKilled s ell E I = 1 := by
        have h0 := erdos1011_killed_nonneg s ell E I
        have h1 := erdos1011_killed_le_one s ell E I
        omega
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      rw [if_neg (by simp [hk]), ih, hk1]
      ring

theorem erdos1011_lp_tight_price_package
    {s ell alpha allow : Nat} {E : Nat → Nat → Bool}
    {A B : Finset (Finset (Fin s))}
    (hA : A ⊆ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha E).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha E).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B) (hBne : B.Nonempty)
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (heallow : ell + (erdos1011CandPairs s ell).countP (fun e => E e.1 e.2) ≤ allow)
    (hcontra : allow < ell + (erdos1011CandPairs s ell).countP (fun e => E e.1 e.2)
      + Erdos1011.supportSurplus A B) :
    ∃ (P : Finset (Finset (Fin s))) (R J : Finset (Fin s)),
      P ⊆ A ∧ J ∈ B ∧ J ⊆ R ∧
      (∀ K ∈ B, ¬ K ⊆ R → K.card < Erdos1011.supportHits P K) ∧
      erdos1011Encode s J ∈ erdos1011CapUniverse s ell alpha ∧
      (erdos1011Encode s J &&& erdos1011Encode s R = erdos1011Encode s J) ∧
      (∀ a b : Nat,
        2 * (allow : Int) + 2 * (Erdos1011.Packing.slack P B + 1 : Nat) ≤
        (erdos1011Weight16 (erdos1011Encode s J) *
          (b + a * erdos1011Weight16
           (erdos1011Outside (erdos1011Encode s R) (erdos1011Encode s J))) : Int) +
        ((erdos1011CapUniverse s ell alpha).map (fun I =>
          (erdos1011Residue (erdos1011Encode s R) (erdos1011Encode s J) a b I : Int) *
            (1 - erdos1011LPKilled s ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs s ell).countP
          (fun e => E e.1 e.2) : Int))) := by
  obtain ⟨P, R, J, hP, _, _, _, hJB, _, hJR, _, _, hnonTight, _, hprice, hsurp⟩ :=
    erdos1011_exists_tight_package hA hB hcompat hBne
  have hjmask : erdos1011Encode s J ∈ erdos1011CapUniverse s ell alpha := by
    obtain ⟨j,hj,hdec⟩ := Finset.mem_image.mp (hB hJB)
    rw [List.mem_toFinset, erdos1011LPActualUniverse, List.mem_filter] at hj
    rw [← hdec, erdos1011_encode_decode (erdos1011_mem_capUniverse hj.1).1]
    exact hj.1
  have hsub : erdos1011Encode s J &&& erdos1011Encode s R = erdos1011Encode s J := by
    apply (erdos1011_decode_subset_iff (erdos1011_encode_lt s J)
      (erdos1011_encode_lt s R)).mp
    rwa [erdos1011_decode_encode, erdos1011_decode_encode]
  refine ⟨P,R,J,hP,hJB,hJR,hnonTight,hjmask,hsub,?_⟩
  intro a b
  have hp := hprice _ (hP.trans hA) le_rfl a b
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
  simp only [Nat.cast_mul, Nat.cast_add]
  omega

#print axioms erdos1011_lp_tight_price_package
