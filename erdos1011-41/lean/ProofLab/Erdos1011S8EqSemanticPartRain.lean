import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Rain
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hAU : ∀ I ∈ A, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hrainbowA : ∀ col ∈ erdos1011ColouringLists 8,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
        = true) →
      ((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => erdos1011IsRainbowMask 8 I col)) ≠ [] →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => E e.1 e.2) : Int) +
        ((A.filter (fun I =>
            erdos1011IsRainbowMask 8 I col = true)).card : Int))
    (hrainbowB : ∀ col ∈ erdos1011ColouringLists 8,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
        = true) →
      ((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => erdos1011IsRainbowMask 8 I col)) ≠ [] →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => E e.1 e.2) : Int) +
        ((B.filter (fun I =>
            erdos1011IsRainbowMask 8 I col = true)).card : Int))
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupRain ell alpha allow R J W smax,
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
  have hmapA : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqACode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ A then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_a (hL I hI))
  have hmapB : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqBCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ B then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_b (hL I hI))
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
  have hfilterCard : ∀ (Fam : Finset Nat),
      (∀ I ∈ Fam, I ∈ erdos1011CapUniverse 8 ell alpha) →
      ∀ p : Nat → Bool,
      (((erdos1011CapUniverse 8 ell alpha).filter p).map
          fun I => if I ∈ Fam then (1 : Int) else 0).sum =
        ((Fam.filter fun I => p I = true).card : Int) :=
    fun Fam hFam p =>
      erdos1011_sum_filter_ind_card hUnodup hFam p
  unfold erdos1011S8EqGroupRain at h
  dsimp only at h
  obtain ⟨col, hcol, h⟩ := List.mem_flatMap.mp h
  by_cases hcond : ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) &&
      ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!))) &&
      !((erdos1011CapUniverse 8 ell alpha).filter
        (fun I => erdos1011IsRainbowMask 8 I col)).isEmpty)
  · rw [if_pos hcond] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hcond
    obtain ⟨⟨hproper, hcanon⟩, hempty⟩ := hcond
    have hne : ((erdos1011CapUniverse 8 ell alpha).filter
        (fun I => erdos1011IsRainbowMask 8 I col)) ≠ [] := by
      intro hempty'
      rw [hempty'] at hempty
      simp at hempty
    have hrain256 : ∀ I ∈ (erdos1011CapUniverse 8 ell alpha).filter
        (fun I => erdos1011IsRainbowMask 8 I col), I < 256 :=
      fun I hI => huniv I (List.mem_filter.mp hI).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · constructor
      · apply erdos1011_row_satisfies_lo
        unfold erdos1011RowSum
        simp only []
        rw [erdos1011_rowSum_append,
          hmapEdge _ (fun e he => (List.mem_filter.mp he).1),
          hmapA _ _ hrain256]
        have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).map
              fun I => (1 : Int) *
                (if I ∈ A then (1 : Int) else 0)) =
            (((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).map
              fun I => if I ∈ A then (1 : Int) else 0) := by
          apply List.map_congr_left
          intro I _
          ring
        rw [h1, hfilterCard A hAU
          (fun I => erdos1011IsRainbowMask 8 I col)]
        exact hrainbowA col hcol hproper hcanon hne
      · intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp
        · apply erdos1011_codes_map_lt _ p hp
          intro e he
          have hbd := hcand e (List.mem_filter.mp he).1
          show 10 * e.1 + e.2 < 4096
          omega
        · apply erdos1011_codes_map_lt _ p hp
          intro I hI
          simp [erdos1011S8EqACode]
          have := hrain256 I hI
          omega
    · constructor
      · apply erdos1011_row_satisfies_lo
        unfold erdos1011RowSum
        simp only []
        rw [erdos1011_rowSum_append,
          hmapEdge _ (fun e he => (List.mem_filter.mp he).1),
          hmapB _ _ hrain256]
        have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).map
              fun I => (1 : Int) *
                (if I ∈ B then (1 : Int) else 0)) =
            (((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).map
              fun I => if I ∈ B then (1 : Int) else 0) := by
          apply List.map_congr_left
          intro I _
          ring
        rw [h1, hfilterCard B hBU
          (fun I => erdos1011IsRainbowMask 8 I col)]
        exact hrainbowB col hcol hproper hcanon hne
      · intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp
        · apply erdos1011_codes_map_lt _ p hp
          intro e he
          have hbd := hcand e (List.mem_filter.mp he).1
          show 10 * e.1 + e.2 < 4096
          omega
        · apply erdos1011_codes_map_lt _ p hp
          intro I hI
          simp [erdos1011S8EqBCode]
          have := hrain256 I hI
          omega
  · rw [if_neg hcond] at h
    exact absurd h (by simp)
