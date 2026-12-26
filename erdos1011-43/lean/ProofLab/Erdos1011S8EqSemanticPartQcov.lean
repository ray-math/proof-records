import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Qcov
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hcovB : Erdos1011Coverage 8 B)
    (hnonTight : ∀ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0 →
      erdos1011Weight16 K < erdos1011CrossCount P K)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupQcov ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hmapQ : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqQCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I => c I * erdos1011S8EqQVal P B I).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_q (hL I hI))
  have hfilterCard : ∀ (Fam : Finset Nat),
      (∀ I ∈ Fam, I ∈ erdos1011CapUniverse 8 ell alpha) →
      ∀ p : Nat → Bool,
      (((erdos1011CapUniverse 8 ell alpha).filter p).map
          fun I => if I ∈ Fam then (1 : Int) else 0).sum =
        ((Fam.filter fun I => p I = true).card : Int) :=
    fun Fam hFam p =>
      erdos1011_sum_filter_ind_card hUnodup hFam p
  unfold erdos1011S8EqGroupQcov at h
  dsimp only at h
  obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.mp h
  rw [List.mem_range] at hv
  by_cases hRv : R.testBit v
  · rw [if_pos hRv] at hsome
    exact absurd hsome (by simp)
  · rw [if_neg hRv] at hsome
    obtain rfl := Option.some.inj hsome.symm
    have hfilter256 : ∀ K ∈
        (erdos1011CapUniverse 8 ell alpha).filter
          (fun K => K.testBit v), K < 256 :=
      fun K hK => huniv K (List.mem_filter.mp hK).1
    constructor
    · apply erdos1011_row_satisfies_lo
      unfold erdos1011RowSum
      simp only []
      rw [hmapQ _ _ hfilter256]
      have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
            (fun K => K.testBit v)).map
            fun K => (1 : Int) * erdos1011S8EqQVal P B K) =
          (((erdos1011CapUniverse 8 ell alpha).filter
            (fun K => K.testBit v)).map
            fun K => if K ∈ B.filter (fun K' =>
                erdos1011Weight16 K' <
                  erdos1011CrossCount P K')
              then (1 : Int) else 0) := by
        apply List.map_congr_left
        intro K _
        rw [erdos1011_s8eqQVal_eq_ind]
        ring
      rw [h1, hfilterCard
        (B.filter (fun K' =>
          erdos1011Weight16 K' < erdos1011CrossCount P K'))
        (fun K hK => hBU K (Finset.mem_filter.mp hK).1)
        (fun K => K.testBit v)]
      obtain ⟨K, hKB, hKv⟩ := hcovB v hv
      have hmask : K &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0 := by
        intro hzero
        have hbit : (K &&& ((2 ^ 8 - 1) ^^^ R)).testBit v =
            true := by
          rw [Nat.testBit_and, hKv]
          simp only [Bool.true_and]
          have hRv' : R.testBit v = false := by
            cases hcase : R.testBit v with
            | false => rfl
            | true => exact absurd hcase hRv
          have h255 : (2 ^ 8 - 1 : Nat).testBit v = true := by
            rw [Nat.testBit_two_pow_sub_one]
            simp [hv]
          rw [Nat.testBit_xor, h255, hRv']
          rfl
        rw [hzero] at hbit
        simp at hbit
      have hlt := hnonTight K hKB hmask
      have hcard : 0 < ((B.filter (fun K' =>
            erdos1011Weight16 K' <
              erdos1011CrossCount P K')).filter
          (fun K => K.testBit v = true)).card :=
        Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hKB, hlt⟩, hKv⟩⟩
      omega
    · intro p hp
      apply erdos1011_codes_map_lt _ p hp
      intro K hK
      simp [erdos1011S8EqQCode]
      have := hfilter256 K hK
      omega
