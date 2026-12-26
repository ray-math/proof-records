import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Tail
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hPA : P ⊆ A)
    (hDC : Erdos1011DegreeCompatible A B)
    (hcontra : (allow : Int) + 1 ≤ (ell : Int) +
        ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int) + erdos1011Surplus A B)
    (hJB : J ∈ B)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupTail ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hcand : ∀ e ∈ erdos1011CandPairs 8 ell,
      e.1 < 10 ∧ e.2 < 10 := by
    intro e he
    have h := erdos1011_mem_candPairs he
    omega
  -- 코드별 행 합 변환
  have hmapP : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqPCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ P then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_p (hL I hI))
  have hmapExc : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqExcCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I => c I * erdos1011S8EqExcVal P B I).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_exc (hL I hI))
  have hmapEdge : ∀ (L : List (Nat × Nat)),
      (∀ e ∈ L, e ∈ erdos1011CandPairs 8 ell) →
      ((L.map fun e => (10 * e.1 + e.2, (1 : Int))).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.countP (fun e => E e.1 e.2) : Int) := by
    intro L hL
    rw [erdos1011_rowSum_map_edge_code (c := 1)
      (val := fun e => if E e.1 e.2 then (1 : Int) else 0)
      (fun e he => erdos1011_s8eqValuation_edge
        (hcand e (hL e he)).1 (hcand e (hL e he)).2)]
    rw [erdos1011_countP_eq_sum_ind]
    simp
  have hweightP : ((erdos1011CapUniverse 8 ell alpha).map
        fun I => (erdos1011Weight16 I : Int) *
          (if I ∈ P then (1 : Int) else 0)).sum =
      erdos1011Weight P := by
    rw [erdos1011_sum_map_ind_finset hUnodup hPU]
    rfl
  have hexcsum : ((erdos1011CapUniverse 8 ell alpha).map
        fun K => (-1 : Int) * erdos1011S8EqExcVal P B K).sum =
      -erdos1011Slack P B := by
    have h1 : ((erdos1011CapUniverse 8 ell alpha).map
          fun K => (-1 : Int) * erdos1011S8EqExcVal P B K) =
        ((erdos1011CapUniverse 8 ell alpha).map
          fun K => (0 : Int) - erdos1011S8EqExcVal P B K) := by
      apply List.map_congr_left
      intro K _
      ring
    rw [h1, erdos1011_sum_map_sub_int]
    have h2 : ((erdos1011CapUniverse 8 ell alpha).map
          fun K => erdos1011S8EqExcVal P B K).sum =
        erdos1011Slack P B := by
      have h3 : ((erdos1011CapUniverse 8 ell alpha).map
            fun K => erdos1011S8EqExcVal P B K) =
          ((erdos1011CapUniverse 8 ell alpha).map
            fun K => ((erdos1011CrossCount P K : Int) -
              erdos1011Weight16 K) *
              (if K ∈ B then (1 : Int) else 0)) := by
        apply List.map_congr_left
        intro K _
        unfold erdos1011S8EqExcVal
        by_cases hK : K ∈ B <;> simp [hK]
      rw [h3, erdos1011_sum_map_ind_finset hUnodup hBU]
      rfl
    rw [h2]
    simp
  have hsurp := erdos1011_surplus_le_weight_sub_slack A B P hPA hDC.1
  unfold erdos1011S8EqGroupTail at h
  dsimp only at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · constructor
    · apply erdos1011_row_satisfies_lo
      unfold erdos1011RowSum
      simp only []
      rw [erdos1011_rowSum_append, erdos1011_rowSum_append,
        hmapP _ _ (fun I hI => huniv I hI), hweightP,
        hmapExc _ _ (fun I hI => huniv I hI), hexcsum,
        hmapEdge _ (fun e he => he)]
      omega
    · intro p hp
      rw [List.mem_append, List.mem_append] at hp
      obtain (hp | hp) | hp := hp
      · apply erdos1011_codes_map_lt _ p hp
        intro I hI
        simp [erdos1011S8EqPCode]
        have := huniv I hI
        omega
      · apply erdos1011_codes_map_lt _ p hp
        intro I hI
        simp [erdos1011S8EqExcCode]
        have := huniv I hI
        omega
      · apply erdos1011_codes_map_lt _ p hp
        intro e he
        have hbd := hcand e he
        show 10 * e.1 + e.2 < 4096
        omega
  · constructor
    · apply erdos1011_row_satisfies_both
      · unfold erdos1011RowSum
        simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        rw [erdos1011_s8eqValuation_b (huniv J (hBU J hJB)),
          if_pos hJB]
        norm_num
      · unfold erdos1011RowSum
        simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        rw [erdos1011_s8eqValuation_b (huniv J (hBU J hJB)),
          if_pos hJB]
        norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp [erdos1011S8EqBCode]
      have := huniv J (hBU J hJB)
      omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only []
      rw [hmapP _ _ (fun I hI => huniv I hI), hweightP]
      exact hW
    · intro p hp
      apply erdos1011_codes_map_lt _ p hp
      intro I hI
      simp [erdos1011S8EqPCode]
      have := huniv I hI
      omega
