import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Exc
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hdom : ∀ J' ∈ B,
      erdos1011Weight16 J' ≤ erdos1011CrossCount P J')
    (hnonTight : ∀ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0 →
      erdos1011Weight16 K < erdos1011CrossCount P K)
    (hW : erdos1011Weight P ≤ W)
    (hexc_le : ∀ K, erdos1011S8EqExcVal P B K ≤ smax) :
    ∀ r ∈ erdos1011S8EqGroupExc ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hmapP : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqPCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ P then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_p (hL I hI))
  have hfilterCard : ∀ (Fam : Finset Nat),
      (∀ I ∈ Fam, I ∈ erdos1011CapUniverse 8 ell alpha) →
      ∀ p : Nat → Bool,
      (((erdos1011CapUniverse 8 ell alpha).filter p).map
          fun I => if I ∈ Fam then (1 : Int) else 0).sum =
        ((Fam.filter fun I => p I = true).card : Int) :=
    fun Fam hFam p =>
      erdos1011_sum_filter_ind_card hUnodup hFam p
  unfold erdos1011S8EqGroupExc at h
  dsimp only at h
  obtain ⟨K, hK, h⟩ := List.mem_flatMap.mp h
  have hK256 := huniv K hK
  have hinter : ∀ I ∈ (erdos1011CapUniverse 8 ell alpha).filter
      (fun I => K &&& I != 0), I < 256 :=
    fun I hI => huniv I (List.mem_filter.mp hI).1
  have hhits : (((erdos1011CapUniverse 8 ell alpha).filter
        (fun I => K &&& I != 0)).map
        fun I => (-1 : Int) *
          (if I ∈ P then (1 : Int) else 0)).sum =
      -(erdos1011CrossCount P K : Int) := by
    have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => K &&& I != 0)).map
          fun I => (-1 : Int) *
            (if I ∈ P then (1 : Int) else 0)) =
        (((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => K &&& I != 0)).map
          fun I => (0 : Int) -
            (if I ∈ P then (1 : Int) else 0)) := by
      apply List.map_congr_left
      intro I _
      ring
    rw [h1, erdos1011_sum_map_sub_int,
      hfilterCard P hPU (fun I => K &&& I != 0)]
    have hfiltereq : P.filter
          (fun I => (K &&& I != 0) = true) =
        P.filter (fun I => K &&& I != 0) :=
      Finset.filter_congr (fun I _ => by simp)
    unfold erdos1011CrossCount
    rw [hfiltereq]
    simp
  have hhits_le : erdos1011CrossCount P K ≤
      (erdos1011CapUniverse 8 ell alpha).length := by
    unfold erdos1011CrossCount
    refine (Finset.card_filter_le _ _).trans ?_
    refine (Finset.card_le_card ?_).trans
      (List.toFinset_card_le _)
    intro I hI
    exact List.mem_toFinset.mpr (hPU I hI)
  have hexc0 : 0 ≤ erdos1011S8EqExcVal P B K :=
    erdos1011_s8eqExcVal_nonneg hdom K
  have hexc_eq : K ∈ B →
      erdos1011S8EqExcVal P B K =
        (erdos1011CrossCount P K : Int) - erdos1011Weight16 K := by
    intro hKB
    unfold erdos1011S8EqExcVal
    rw [if_pos hKB]
  have hq_eq : erdos1011S8EqQVal P B K = 1 →
      K ∈ B ∧ erdos1011Weight16 K < erdos1011CrossCount P K := by
    intro hq
    unfold erdos1011S8EqQVal at hq
    by_cases h : K ∈ B ∧
        erdos1011Weight16 K < erdos1011CrossCount P K
    · exact h
    · rw [if_neg h] at hq
      omega
  have hq_zero_exc : erdos1011S8EqQVal P B K = 0 →
      erdos1011S8EqExcVal P B K = 0 := by
    intro hq
    by_cases hKB : K ∈ B
    · have hnot : ¬ erdos1011Weight16 K <
          erdos1011CrossCount P K := by
        intro hlt
        unfold erdos1011S8EqQVal at hq
        rw [if_pos ⟨hKB, hlt⟩] at hq
        omega
      have hdomK := hdom K hKB
      rw [hexc_eq hKB]
      omega
    · unfold erdos1011S8EqExcVal
      rw [if_neg hKB]
  simp only [List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  · constructor
    · apply erdos1011_row_satisfies_lo
      unfold erdos1011RowSum
      simp only [List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_nil, List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_exc hK256,
        hmapP _ _ hinter, hhits,
        erdos1011_s8eqValuation_b hK256]
      by_cases hKB : K ∈ B
      · rw [if_pos hKB, hexc_eq hKB]
        omega
      · rw [if_neg hKB]
        have hexcK : erdos1011S8EqExcVal P B K = 0 := by
          unfold erdos1011S8EqExcVal
          rw [if_neg hKB]
        omega
    · intro p hp
      simp only [List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false, or_assoc] at hp
      rcases hp with rfl | ⟨I, hI, rfl⟩ | rfl
      · simp [erdos1011S8EqExcCode]
        omega
      · simp [erdos1011S8EqPCode]
        have := hinter I hI
        omega
      · simp [erdos1011S8EqBCode]
        omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_nil, List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_exc hK256,
        hmapP _ _ hinter, hhits,
        erdos1011_s8eqValuation_b hK256]
      by_cases hKB : K ∈ B
      · rw [if_pos hKB, hexc_eq hKB]
        omega
      · rw [if_neg hKB]
        have hexcK : erdos1011S8EqExcVal P B K = 0 := by
          unfold erdos1011S8EqExcVal
          rw [if_neg hKB]
        omega
    · intro p hp
      simp only [List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false, or_assoc] at hp
      rcases hp with rfl | ⟨I, hI, rfl⟩ | rfl
      · simp [erdos1011S8EqExcCode]
        omega
      · simp [erdos1011S8EqPCode]
        have := hinter I hI
        omega
      · simp [erdos1011S8EqBCode]
        omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_exc hK256,
        erdos1011_s8eqValuation_q hK256]
      by_cases hq : erdos1011S8EqQVal P B K = 1
      · rw [hq]
        have hle := hexc_le K
        have hmax : (smax : Int) ≤ ((max smax 1 : Nat) : Int) := by
          omega
        omega
      · have hq0 : erdos1011S8EqQVal P B K = 0 := by
          rcases erdos1011_s8eqQVal_zero_or_one P B K with h0 | h1
          · exact h0
          · exact absurd h1 hq
        rw [hq0, hq_zero_exc hq0]
        norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [erdos1011S8EqExcCode, erdos1011S8EqQCode] <;> omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_q hK256,
        erdos1011_s8eqValuation_exc hK256]
      by_cases hq : erdos1011S8EqQVal P B K = 1
      · obtain ⟨hKB, hlt⟩ := hq_eq hq
        rw [hq, hexc_eq hKB]
        omega
      · have hq0 : erdos1011S8EqQVal P B K = 0 := by
          rcases erdos1011_s8eqQVal_zero_or_one P B K with h0 | h1
          · exact h0
          · exact absurd h1 hq
        rw [hq0]
        omega
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [erdos1011S8EqQCode, erdos1011S8EqExcCode] <;> omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_q hK256,
        erdos1011_s8eqValuation_b hK256]
      by_cases hq : erdos1011S8EqQVal P B K = 1
      · obtain ⟨hKB, -⟩ := hq_eq hq
        rw [hq, if_pos hKB]
        norm_num
      · have hq0 : erdos1011S8EqQVal P B K = 0 := by
          rcases erdos1011_s8eqQVal_zero_or_one P B K with h0 | h1
          · exact h0
          · exact absurd h1 hq
        rw [hq0]
        split <;> omega
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [erdos1011S8EqQCode, erdos1011S8EqBCode] <;> omega
  · -- R 밖 원소는 q=b
    by_cases hsub : K &&& ((2 ^ 8 - 1) ^^^ R) = 0
    · have hsub' : (decide (K &&& ((2 ^ 8 - 1) ^^^ R) = 0) :
          Bool) = true := decide_eq_true hsub
      rw [if_pos hsub'] at h
      exact absurd h (by simp)
    · have hsub' : ¬ (decide (K &&& ((2 ^ 8 - 1) ^^^ R) = 0) :
          Bool) = true := fun ht => hsub (of_decide_eq_true ht)
      rw [if_neg hsub'] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      constructor
      · apply erdos1011_row_satisfies_lo
        unfold erdos1011RowSum
        simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        rw [erdos1011_s8eqValuation_q hK256,
          erdos1011_s8eqValuation_b hK256]
        by_cases hKB : K ∈ B
        · have hlt := hnonTight K hKB hsub
          have hq : erdos1011S8EqQVal P B K = 1 := by
            unfold erdos1011S8EqQVal
            rw [if_pos ⟨hKB, hlt⟩]
          rw [hq, if_pos hKB]
          norm_num
        · have hq : erdos1011S8EqQVal P B K = 0 := by
            unfold erdos1011S8EqQVal
            rw [if_neg (fun h => hKB h.1)]
          rw [hq, if_neg hKB]
          norm_num
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
          simp [erdos1011S8EqQCode, erdos1011S8EqBCode] <;> omega
