import ProofLab.Erdos1011S8EqSemanticCore

/-- base LP 행(s=8)의 계수 코드는 전부 2148 미만이다. -/
theorem erdos1011_lpRows8_codes_lt
    {ell alpha allow emax ext R J t : Nat} (hell : ell ≤ 8) :
    ∀ r ∈ erdos1011LPRows 8 ell alpha allow emax ext R J t,
      ∀ p ∈ r.coeffs, p.1 < 2148 := by
  intro r hr
  have hcand : ∀ e ∈ erdos1011CandPairs 8 ell,
      10 * e.1 + e.2 < 2148 := by
    intro e he
    have h := erdos1011_mem_candPairs he
    omega
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hcoverCand : ∀ I ∈ erdos1011CoverCandidates 8 ell alpha R,
      I ∈ erdos1011CapUniverse 8 ell alpha := by
    intro I hI
    unfold erdos1011CoverCandidates at hI
    exact (List.mem_filter.mp hI).1
  unfold erdos1011LPRows at hr
  dsimp only at hr
  simp only [List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at hr
  obtain h | hr := hr
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, hsome⟩ := List.mem_filterMap.mp h
    rw [List.mem_range] at ha hb hc
    by_cases hcond : a < b && b < c
    · rw [if_pos hcond] at hsome
      obtain rfl := Option.some.inj hsome.symm
      apply erdos1011_codes_filterMap_lt
      intro e he p hpe
      by_cases hcyc : erdos1011IsCyclePair ell e.1 e.2
      · rw [if_pos hcyc] at hpe
        exact absurd hpe (by simp)
      · rw [if_neg hcyc] at hpe
        obtain rfl := Option.some.inj hpe.symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp <;> omega
    · rw [if_neg hcond] at hsome
      exact absurd hsome (by simp)
  obtain h | hr := hr
  · obtain ⟨S, hS, hsome⟩ := List.mem_filterMap.mp h
    by_cases hcond : erdos1011Weight16 S = alpha + 1 &&
        (List.range ell).all (fun i =>
          !(S.testBit i &&
            S.testBit (if i + 1 < ell then i + 1 else 0)))
    · rw [if_pos hcond] at hsome
      obtain rfl := Option.some.inj hsome.symm
      exact erdos1011_codes_map_lt
        (fun e he => hcand e (List.mem_filter.mp he).1)
    · rw [if_neg hcond] at hsome
      exact absurd hsome (by simp)
  obtain h | hr := hr
  · subst h
    exact erdos1011_codes_map_lt hcand
  obtain h | hr := hr
  · by_cases hext : ext = 1
    · rw [if_pos hext] at h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hcand e (List.mem_filter.mp he).1
    · by_cases hext2 : ext = 2
      · rw [if_neg hext, if_pos hext2] at h
        obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
        obtain ⟨f, hf, hsome⟩ := List.mem_filterMap.mp h
        by_cases hcond : e.1 < f.1 && e.1 ≠ f.1 && e.1 ≠ f.2 &&
            e.2 ≠ f.1 && e.2 ≠ f.2
        · rw [if_pos hcond] at hsome
          obtain rfl := Option.some.inj hsome.symm
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with rfl | rfl
          · exact hcand e (List.mem_filter.mp he).1
          · exact hcand f (List.mem_filter.mp hf).1
        · rw [if_neg hcond] at hsome
          exact absurd hsome (by simp)
      · rw [if_neg hext, if_neg hext2] at h
        exact absurd h (by simp)
  obtain h | hr := hr
  · obtain ⟨I, hI, h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · intro p hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨e, he, rfl⟩
      · simp
        have := huniv I hI
        omega
      · exact hcand e (List.mem_filter.mp he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hcand e (List.mem_filter.mp he).1
      · simp
        have := huniv I hI
        omega
  obtain h | hr := hr
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨I, hI, hsome⟩ := List.mem_filterMap.mp hp
      by_cases hex : erdos1011Residue R J a b I = 0
      · rw [if_pos hex] at hsome
        exact absurd hsome (by simp)
      · rw [if_neg hex] at hsome
        obtain rfl : p = (100 + I,
            (erdos1011Residue R J a b I : Int)) :=
          Option.some.inj hsome.symm
        simp
        have := huniv I hI
        omega
    · exact erdos1011_codes_map_lt hcand p hp
  obtain h | hr := hr
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hcand e (List.mem_filter.mp he).1
  obtain h | hr := hr
  · subst h
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp
    omega
  obtain h | h := hr
  · unfold erdos1011LPRainbowRows at h
    obtain ⟨col, hcol, hsome⟩ := List.mem_filterMap.mp h
    by_cases hcond : ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!) &&
        ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          (fun perm => decide (col ≤ col.map (fun c => perm[c]!))))
    · rw [if_pos hcond] at hsome
      by_cases hempty : ((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => erdos1011IsRainbowMask 8 I col)).isEmpty
      · rw [if_pos hempty] at hsome
        exact absurd hsome (by simp)
      · rw [if_neg hempty] at hsome
        obtain rfl := Option.some.inj hsome.symm
        intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp
        · exact erdos1011_codes_map_lt
            (fun e he => hcand e (List.mem_filter.mp he).1) p hp
        · apply erdos1011_codes_map_lt _ p hp
          intro I hI
          have := huniv I (List.mem_filter.mp hI).1
          omega
    · rw [if_neg hcond] at hsome
      exact absurd hsome (by simp)
  · unfold erdos1011LPCoverRows at h
    dsimp only at h
    by_cases ht : 2 ≤ t
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
      dsimp only at h
      simp only [List.mem_cons, List.mem_append, or_assoc] at h
      rcases h with rfl | h | h | h
      · apply erdos1011_codes_map_lt
        intro I hI
        have := huniv I (hcoverCand I hI)
        omega
      · obtain ⟨I, hI, rfl⟩ := List.mem_map.mp h
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp
        · have := huniv I (hcoverCand I hI)
          omega
        · have := huniv I (hcoverCand I hI)
          omega
      · obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.mp h
        by_cases hRv : R.testBit v
        · rw [if_pos hRv] at hsome
          exact absurd hsome (by simp)
        · rw [if_neg hRv] at hsome
          obtain rfl := Option.some.inj hsome.symm
          apply erdos1011_codes_map_lt
          intro I hI
          have := huniv I (hcoverCand I (List.mem_filter.mp hI).1)
          omega
      · obtain ⟨col, hcol, hsome⟩ := List.mem_filterMap.mp h
        by_cases hcond : ((List.range ell).all (fun i =>
              col[i]! != col[if i + 1 < ell then i + 1 else 0]!) &&
            ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
                [1, 2, 0], [2, 0, 1], [2, 1, 0]] :
              List (List Nat)).all
              (fun perm =>
                decide (col ≤ col.map (fun c => perm[c]!))))
        · rw [if_pos hcond] at hsome
          by_cases hempty :
              ((erdos1011CapUniverse 8 ell alpha).filter
                (fun I => erdos1011IsRainbowMask 8 I col)).isEmpty
          · rw [if_pos hempty] at hsome
            exact absurd hsome (by simp)
          · rw [if_neg hempty] at hsome
            obtain rfl := Option.some.inj hsome.symm
            intro p hp
            rw [List.mem_append, List.mem_append] at hp
            obtain (hp | hp) | hp := hp
            · obtain ⟨I, hI, hsome⟩ := List.mem_filterMap.mp hp
              by_cases hIR : I &&& ((2 ^ 8 - 1) ^^^ R) = 0
              · rw [if_pos hIR] at hsome
                exact absurd hsome (by simp)
              · rw [if_neg hIR] at hsome
                obtain rfl : p = (1124 + I, (-1 : Int)) :=
                  Option.some.inj hsome.symm
                simp
                have := huniv I (List.mem_filter.mp hI).1
                omega
            · exact erdos1011_codes_map_lt
                (fun e he => hcand e (List.mem_filter.mp he).1) p hp
            · apply erdos1011_codes_map_lt _ p hp
              intro I hI
              have := huniv I
                (List.mem_filter.mp (List.mem_filter.mp hI).1).1
              omega
        · rw [if_neg hcond] at hsome
          exact absurd hsome (by simp)
    · interval_cases t <;> simp at h

