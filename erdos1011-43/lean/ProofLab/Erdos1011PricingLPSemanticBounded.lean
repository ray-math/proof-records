import ProofLab.Erdos1011PricingLPSemantic

/- The alpha-row generator quantifies S only over range (2^s).
   Retain the older theorem; expose the actually needed bounded premise. -/

theorem erdos1011_lpValuation_satisfies_rows_bounded
    {s ell alpha allow emax ext R J t : Nat}
    (hs : s ≤ 10) (hell : 5 ≤ ell) (hells : ell ≤ s)
    {E : Nat → Nat → Bool} {F : List Nat}
    (htri : ∀ a b c : Nat, a < b → b < c → c < s →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => E e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int))
    (halpha : ∀ S : Nat, S < 2 ^ s → erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧
          S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs s ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => E e.1 e.2) : Int))
    (hedge : ((erdos1011CandPairs s ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hext1 : ext = 1 → ∀ e ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → E e.1 e.2 = false)
    (hext2 : ext = 2 → ∀ e ∈ erdos1011CandPairs s ell,
      ∀ f ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → ell ≤ f.1 → e.1 < f.1 →
      e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      ¬ (E e.1 e.2 = true ∧ E f.1 f.2 = true))
    (hprice : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * (allow : Int) + 2 * t ≤
        (erdos1011Weight16 J *
          (b + a * erdos1011Weight16
            (erdos1011Outside R J)) : Int) +
        ((erdos1011CapUniverse s ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            (1 - erdos1011LPKilled s ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs s ell).countP
          (fun e => E e.1 e.2) : Int)))
    (hj : ∀ e ∈ erdos1011CandPairs s ell,
      J.testBit e.1 → J.testBit e.2 → E e.1 e.2 = false)
    (hclose : E 0 (ell - 1) = false)
    (hrainbow : ∀ col ∈ erdos1011ColouringLists s,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
        = true) →
      ((erdos1011CapUniverse s ell alpha).filter
          (fun I => erdos1011IsRainbowMask s I col)) ≠ [] →
      1 ≤ (((erdos1011CandPairs s ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => E e.1 e.2) : Int) +
        (((erdos1011CapUniverse s ell alpha).filter
            (fun I => erdos1011IsRainbowMask s I col)).map
          (fun I => 1 - erdos1011LPKilled s ell E I)).sum)
    (hcover : 2 ≤ t →
      (((erdos1011CoverCandidates s ell alpha R).countP
          (fun I => I ∈ F) : Int) ≤ (t : Int) - 1) ∧
      (∀ I ∈ erdos1011CoverCandidates s ell alpha R,
        I ∈ F → erdos1011LPKilled s ell E I = 0) ∧
      (∀ v : Nat, v < s → ¬ R.testBit v →
        ∃ I ∈ erdos1011CoverCandidates s ell alpha R,
          I ∈ F ∧ I.testBit v) ∧
      (∀ col ∈ erdos1011ColouringLists s,
        ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!)
          = true) →
        (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
          = true) →
        ((erdos1011CapUniverse s ell alpha).filter
            (fun I => erdos1011IsRainbowMask s I col)) ≠ [] →
        1 ≤ ((((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)).filter
            (fun I => I &&& ((2 ^ s - 1) ^^^ R) ≠ 0)).countP
              (fun I => I ∈ F) : Int) +
          (((erdos1011CandPairs s ell).filter (fun e =>
              col[e.1]! == col[e.2]!)).countP
                (fun e => E e.1 e.2) : Int) +
          ((((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)).filter
            (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).map
            (fun I => 1 - erdos1011LPKilled s ell E I)).sum)) :
    ∀ r ∈ erdos1011LPRows s ell alpha allow emax ext R J t,
      r.Satisfies (erdos1011LPValuation s ell E F) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r hr
  -- 후보 쌍과 universe 원소의 범위
  have hcand : ∀ e ∈ erdos1011CandPairs s ell,
      e.1 < 10 ∧ e.2 < 10 := by
    intro e he
    have h := erdos1011_mem_candPairs he
    omega
  have huniv : ∀ I ∈ erdos1011CapUniverse s ell alpha,
      I < 1024 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    have h2 : 2 ^ s ≤ 1024 := by
      calc 2 ^ s ≤ 2 ^ 10 :=
            Nat.pow_le_pow_right (by norm_num) hs
        _ = 1024 := by norm_num
    omega
  have hcoverCand : ∀ I ∈ erdos1011CoverCandidates s ell alpha R,
      I ∈ erdos1011CapUniverse s ell alpha ∧
        I &&& ((2 ^ s - 1) ^^^ R) ≠ 0 := by
    intro I hI
    unfold erdos1011CoverCandidates at hI
    obtain ⟨hIu, hcond⟩ := List.mem_filter.mp hI
    exact ⟨hIu, by simpa using hcond⟩
  unfold erdos1011LPRows at hr
  dsimp only at hr
  simp only [List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at hr
  obtain h | hr := hr
  · -- 삼각형 행
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, hsome⟩ := List.mem_filterMap.mp h
    rw [List.mem_range] at ha hb hc
    by_cases hcond : a < b && b < c
    · rw [if_pos hcond] at hsome
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain rfl := Option.some.inj hsome.symm
      constructor
      · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hb
        subst hb
        unfold erdos1011RowSum
        simp only []
        have hsum := erdos1011_rowSum_filterMap_edge
          (s := s) (ell := ell) (E := E) (F := F)
          [(a, b), (a, c), (b, c)]
          (fun e => erdos1011IsCyclePair ell e.1 e.2) 1 (by
            intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl <;> simp <;> omega)
        rw [hsum]
        have := htri a b c hcond.1 hcond.2 hc
        omega
      · intro p hp
        obtain ⟨e, he, hsome⟩ := List.mem_filterMap.mp hp
        by_cases hcyc : erdos1011IsCyclePair ell e.1 e.2
        · rw [if_pos hcyc] at hsome
          exact absurd hsome (by simp)
        · rw [if_neg hcyc] at hsome
          obtain rfl := Option.some.inj hsome.symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> simp <;> omega
    · rw [if_neg hcond] at hsome
      exact absurd hsome (by simp)
  obtain h | hr := hr
  · -- α cap 행
    obtain ⟨S, hS, hsome⟩ := List.mem_filterMap.mp h
    by_cases hcond : erdos1011Weight16 S = alpha + 1 &&
        (List.range ell).all (fun i =>
          !(S.testBit i &&
            S.testBit (if i + 1 < ell then i + 1 else 0)))
    · rw [if_pos hcond] at hsome
      obtain rfl := Option.some.inj hsome.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hcond
      constructor
      · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hb
        subst hb
        unfold erdos1011RowSum
        simp only []
        rw [erdos1011_rowSum_map_edge _ (-1) (fun e he =>
          hcand e (List.mem_filter.mp he).1)]
        have h1 := halpha S (List.mem_range.mp hS) hcond.1 (by
          intro i hi hboth
          have := hcond.2 i hi
          rw [hboth.1, hboth.2] at this
          simp at this)
        omega
      · intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨e, he, rfl⟩ := hp
        have := hcand e (List.mem_filter.mp he).1
        simp
        omega
    · rw [if_neg hcond] at hsome
      exact absurd hsome (by simp)
  obtain h | hr := hr
  · -- 간선 수 행
    subst h
    constructor
    · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at hb
      subst hb
      unfold erdos1011RowSum
      simp only []
      rw [erdos1011_rowSum_map_edge _ 1 hcand]
      omega
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have := hcand e he
      simp
      omega
  obtain h | hr := hr
  · -- 외곽 제한 행
    by_cases hext : ext = 1
    · rw [if_pos hext] at h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨hecand, heell⟩ := List.mem_filter.mp he
      simp only [decide_eq_true_eq] at heell
      constructor
      · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hb
        subst hb
        unfold erdos1011RowSum
        simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        have hbd := hcand e hecand
        rw [erdos1011_lpValuation_edge hbd.1 hbd.2,
          hext1 hext e hecand heell]
        simp
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        have := hcand e hecand
        simp
        omega
    · by_cases hext2' : ext = 2
      · rw [if_neg hext, if_pos hext2'] at h
        obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
        obtain ⟨f, hf, hsome⟩ := List.mem_filterMap.mp h
        obtain ⟨hecand, heell⟩ := List.mem_filter.mp he
        obtain ⟨hfcand, hfell⟩ := List.mem_filter.mp hf
        simp only [decide_eq_true_eq] at heell hfell
        by_cases hcond : e.1 < f.1 && e.1 ≠ f.1 && e.1 ≠ f.2 &&
            e.2 ≠ f.1 && e.2 ≠ f.2
        · rw [if_pos hcond] at hsome
          obtain rfl := Option.some.inj hsome.symm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          constructor
          · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
            simp only [Option.mem_def, Option.some.injEq] at hb
            subst hb
            unfold erdos1011RowSum
            simp only [List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            have hbe := hcand e hecand
            have hbf := hcand f hfcand
            rw [erdos1011_lpValuation_edge hbe.1 hbe.2,
              erdos1011_lpValuation_edge hbf.1 hbf.2]
            have hnot := hext2 hext2' e hecand f hfcand heell hfell
              hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2
              hcond.2
            cases hEe : E e.1 e.2 <;> cases hEf : E f.1 f.2 <;>
              simp [hEe, hEf] at hnot ⊢
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil,
              or_false] at hp
            rcases hp with rfl | rfl
            · have := hcand e hecand
              simp
              omega
            · have := hcand f hfcand
              simp
              omega
        · rw [if_neg hcond] at hsome
          exact absurd hsome (by simp)
      · rw [if_neg hext, if_neg hext2'] at h
        exact absurd h (by simp)
  obtain h | hr := hr
  · -- k_I 정의 행
    obtain ⟨I, hI, h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · constructor
      · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hb
        subst hb
        unfold erdos1011RowSum
        simp only [List.map_cons, List.sum_cons]
        rw [erdos1011_lpValuation_killed (huniv I hI),
          erdos1011_rowSum_map_edge _ (-1) (fun e he =>
            hcand e (List.mem_filter.mp he).1)]
        by_cases hk : (erdos1011CandPairs s ell).any (fun e =>
            I.testBit e.1 && I.testBit e.2 && E e.1 e.2)
        · rw [if_pos hk]
          obtain ⟨e, he, hecond⟩ := List.any_eq_true.mp hk
          have hcount : 1 ≤ (((erdos1011CandPairs s ell).filter
              (fun e => I.testBit e.1 && I.testBit e.2)).countP
                (fun e => E e.1 e.2) : Int) := by
            have hmem : e ∈ (erdos1011CandPairs s ell).filter
                (fun e => I.testBit e.1 && I.testBit e.2) := by
              rw [List.mem_filter]
              simp only [Bool.and_eq_true] at hecond
              exact ⟨he, by simp [hecond.1.1, hecond.1.2]⟩
            have hE : E e.1 e.2 = true := by
              simp only [Bool.and_eq_true] at hecond
              exact hecond.2
            have := erdos1011_countP_pos_of_mem (p := fun e => E e.1 e.2) hmem hE
            omega
          omega
        · rw [if_neg hk]
          simp
      · intro p hp
        simp only [List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨e, he, rfl⟩
        · simp
          have := huniv I hI
          omega
        · have := hcand e (List.mem_filter.mp he).1
          simp
          omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨hecand, heI⟩ := List.mem_filter.mp he
      simp only [Bool.and_eq_true] at heI
      constructor
      · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hb
        subst hb
        unfold erdos1011RowSum
        simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        have hbd := hcand e hecand
        rw [erdos1011_lpValuation_edge hbd.1 hbd.2,
          erdos1011_lpValuation_killed (huniv I hI)]
        by_cases hEe : E e.1 e.2
        · rw [if_pos hEe]
          have hk : (erdos1011CandPairs s ell).any (fun e =>
              I.testBit e.1 && I.testBit e.2 && E e.1 e.2) = true :=
            List.any_eq_true.mpr ⟨e, hecand, by
              simp [heI.1, heI.2, hEe]⟩
          rw [if_pos hk]
          norm_num
        · rw [if_neg hEe]
          cases hk : (erdos1011CandPairs s ell).any (fun e =>
              I.testBit e.1 && I.testBit e.2 && E e.1 e.2) <;>
            simp
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · have := hcand e hecand
          simp
          omega
        · simp
          have := huniv I hI
          omega
  obtain h | hr := hr
  · -- 가격 행
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at ha hb
    constructor
    · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at hb
      subst hb
      unfold erdos1011RowSum
      simp only []
      rw [erdos1011_rowSum_append,
        erdos1011_rowSum_filterMap_price _ _ huniv,
        erdos1011_rowSum_map_edge _ (-2) hcand]
      have hpr := hprice a ha b hb
      have hsplit : ((erdos1011CapUniverse s ell alpha).map
            (fun I => (erdos1011Residue R J a b I : Int) *
              erdos1011LPKilled s ell E I)).sum =
          ((erdos1011CapUniverse s ell alpha).map
            (fun I => (erdos1011Residue R J a b I : Int))).sum -
          ((erdos1011CapUniverse s ell alpha).map
            (fun I => (erdos1011Residue R J a b I : Int) *
              (1 - erdos1011LPKilled s ell E I))).sum := by
        rw [← erdos1011_sum_map_sub_int]
        congr 1
        apply List.map_congr_left
        intro I _
        ring
      have htotal : ((erdos1011CapUniverse s ell alpha).map
            (fun I => (erdos1011Residue R J a b I : Int))).sum =
          ((erdos1011CapUniverse s ell alpha).map
            (erdos1011Residue R J a b)).sum := by
        rw [erdos1011_sum_map_natCast_int]
      have hbase : ((erdos1011Weight16 J *
            (b + a * erdos1011Weight16
              (erdos1011Outside R J)) : Nat) : Int) =
          (erdos1011Weight16 J : Int) *
            ((b : Int) + (a : Int) *
              (erdos1011Weight16
                (erdos1011Outside R J) : Int)) := by
        push_cast
        ring
      omega
    · intro p hp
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
      · simp only [List.mem_map] at hp
        obtain ⟨e, he, rfl⟩ := hp
        have := hcand e he
        simp
        omega
  obtain h | hr := hr
  · -- J 독립 행
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hecand, heJ⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true] at heJ
    constructor
    · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at hb
      subst hb
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hbd := hcand e hecand
      rw [erdos1011_lpValuation_edge hbd.1 hbd.2,
        hj e hecand heJ.1 heJ.2]
      simp
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      have := hcand e hecand
      simp
      omega
  obtain h | hr := hr
  · -- 닫는 간선 행
    subst h
    constructor
    · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at hb
      subst hb
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hval : erdos1011LPValuation s ell E F (ell - 1) = 0 := by
        have h1 : ell - 1 < 100 := by omega
        unfold erdos1011LPValuation
        rw [if_pos h1]
        have hdiv : (ell - 1) / 10 = 0 := by omega
        have hmod : (ell - 1) % 10 = ell - 1 := by omega
        rw [hdiv, hmod, hclose]
        simp
      rw [hval]
      norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp
      omega
  obtain h | h := hr
  · -- rainbow 행
    unfold erdos1011LPRainbowRows at h
    obtain ⟨col, hcol, hsome⟩ := List.mem_filterMap.mp h
    by_cases hcond : ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!) &&
        ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          (fun perm => decide (col ≤ col.map (fun c => perm[c]!))))
    · rw [if_pos hcond] at hsome
      simp only [Bool.and_eq_true] at hcond
      by_cases hempty : ((erdos1011CapUniverse s ell alpha).filter
          (fun I => erdos1011IsRainbowMask s I col)).isEmpty
      · rw [if_pos hempty] at hsome
        exact absurd hsome (by simp)
      · rw [if_neg hempty] at hsome
        obtain rfl := Option.some.inj hsome.symm
        constructor
        · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
          simp only [Option.mem_def, Option.some.injEq] at hb
          subst hb
          unfold erdos1011RowSum
          simp only []
          rw [erdos1011_rowSum_append,
            erdos1011_rowSum_map_edge _ (-1) (fun e he =>
              hcand e (List.mem_filter.mp he).1),
            erdos1011_rowSum_map_killed _ (fun _ => 1) (fun I hI =>
              huniv I (List.mem_filter.mp hI).1)]
          have hne : ((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)) ≠ [] := by
            intro hempty'
            rw [hempty'] at hempty
            simp at hempty
          have hr := hrainbow col hcol hcond.1 hcond.2 hne
          have hsplit : (((erdos1011CapUniverse s ell alpha).filter
                (fun I => erdos1011IsRainbowMask s I col)).map
              (fun I => (1 : Int) *
                erdos1011LPKilled s ell E I)).sum =
              (((erdos1011CapUniverse s ell alpha).filter
                (fun I => erdos1011IsRainbowMask s I col)).length :
                Int) -
              (((erdos1011CapUniverse s ell alpha).filter
                (fun I => erdos1011IsRainbowMask s I col)).map
              (fun I => 1 - erdos1011LPKilled s ell E I)).sum := by
            have hlen : (((erdos1011CapUniverse s ell alpha).filter
                  (fun I => erdos1011IsRainbowMask s I col)).map
                (fun _ => (1 : Int))).sum =
                (((erdos1011CapUniverse s ell alpha).filter
                  (fun I => erdos1011IsRainbowMask s I col)).length :
                  Int) := by
              rw [erdos1011_sum_map_one_int]
            rw [← hlen, ← erdos1011_sum_map_sub_int]
            congr 1
            apply List.map_congr_left <;> intro I _ <;> ring
          omega
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · simp only [List.mem_map] at hp
            obtain ⟨e, he, rfl⟩ := hp
            have := hcand e (List.mem_filter.mp he).1
            simp
            omega
          · simp only [List.mem_map] at hp
            obtain ⟨I, hI, rfl⟩ := hp
            simp
            have := huniv I (List.mem_filter.mp hI).1
            omega
    · rw [if_neg hcond] at hsome
      exact absurd hsome (by simp)
  · -- cover 행
    unfold erdos1011LPCoverRows at h
    dsimp only at h
    by_cases ht : 2 ≤ t
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
      dsimp only at h
      obtain ⟨hcard, hfind, hfcov, hfcrit⟩ := hcover ht
      simp only [List.mem_cons, List.mem_append, or_assoc] at h
      rcases h with rfl | h | h | h
      · constructor
        · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
          simp only [Option.mem_def, Option.some.injEq] at hb
          subst hb
          unfold erdos1011RowSum
          simp only []
          rw [erdos1011_rowSum_map_cover _ 1]
          omega
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨I, hI, rfl⟩ := hp
          simp
          have := huniv I (hcoverCand I hI).1
          omega
      · obtain ⟨I, hI, rfl⟩ := List.mem_map.mp h
        constructor
        · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
          simp only [Option.mem_def, Option.some.injEq] at hb
          subst hb
          unfold erdos1011RowSum
          simp only [List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          rw [erdos1011_lpValuation_cover,
            erdos1011_lpValuation_killed
              (huniv I (hcoverCand I hI).1)]
          by_cases hIF : I ∈ F
          · rw [if_pos hIF]
            have hk := hfind I hI hIF
            unfold erdos1011LPKilled erdos1011LPInd at hk
            by_cases hkk : (erdos1011CandPairs s ell).any (fun e =>
                I.testBit e.1 && I.testBit e.2 && E e.1 e.2)
            · rw [if_pos hkk] at hk
              norm_num at hk
            · rw [if_neg hkk]
              norm_num
          · rw [if_neg hIF]
            cases hk : (erdos1011CandPairs s ell).any (fun e =>
                I.testBit e.1 && I.testBit e.2 && E e.1 e.2) <;>
              simp
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp
            have := huniv I (hcoverCand I hI).1
            omega
          · simp
            have := huniv I (hcoverCand I hI).1
            omega
      · obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.mp h
        rw [List.mem_range] at hv
        by_cases hRv : R.testBit v
        · rw [if_pos hRv] at hsome
          exact absurd hsome (by simp)
        · rw [if_neg hRv] at hsome
          obtain rfl := Option.some.inj hsome.symm
          constructor
          · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
            simp only [Option.mem_def, Option.some.injEq] at hb
            subst hb
            unfold erdos1011RowSum
            simp only []
            rw [erdos1011_rowSum_map_cover _ (-1)]
            obtain ⟨I, hI, hIF, hIv⟩ := hfcov v hv hRv
            have hmem : I ∈ (erdos1011CoverCandidates s ell alpha
                R).filter (fun I => I.testBit v) :=
              List.mem_filter.mpr ⟨hI, hIv⟩
            have hcount : 1 ≤ (((erdos1011CoverCandidates s ell
                alpha R).filter (fun I => I.testBit v)).countP
                  (fun I => decide (I ∈ F)) : Int) := by
              have := erdos1011_countP_pos_of_mem (p := fun I => decide (I ∈ F)) hmem (by simp [hIF])
              omega
            omega
          · intro p hp
            simp only [List.mem_map] at hp
            obtain ⟨I, hI, rfl⟩ := hp
            simp
            have := huniv I
              (hcoverCand I (List.mem_filter.mp hI).1).1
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
          simp only [Bool.and_eq_true] at hcond
          by_cases hempty :
              ((erdos1011CapUniverse s ell alpha).filter
                (fun I => erdos1011IsRainbowMask s I col)).isEmpty
          · rw [if_pos hempty] at hsome
            exact absurd hsome (by simp)
          · rw [if_neg hempty] at hsome
            obtain rfl := Option.some.inj hsome.symm
            constructor
            · refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
              simp only [Option.mem_def, Option.some.injEq] at hb
              subst hb
              unfold erdos1011RowSum
              simp only []
              rw [erdos1011_rowSum_append,
                erdos1011_rowSum_append]
              have hne : ((erdos1011CapUniverse s ell alpha).filter
                  (fun I => erdos1011IsRainbowMask s I col)) ≠ [] := by
                intro hempty'
                rw [hempty'] at hempty
                simp at hempty
              have hr := hfcrit col hcol hcond.1 hcond.2 hne
              -- cover 계수 합
              have hcovsum :
                  ((((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filterMap (fun I =>
                      if I &&& ((2 ^ s - 1) ^^^ R) = 0 then none
                      else some (1124 + I, (-1 : Int)))).map
                    fun p => p.2 *
                      erdos1011LPValuation s ell E F p.1).sum =
                  -((((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filter
                    (fun I => I &&& ((2 ^ s - 1) ^^^ R) ≠ 0)).countP
                      (fun I => I ∈ F) : Int) := by
                have h1 : ((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filterMap (fun I =>
                      if I &&& ((2 ^ s - 1) ^^^ R) = 0 then none
                      else some (1124 + I, (-1 : Int))) =
                    (((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filter
                      (fun I => I &&& ((2 ^ s - 1) ^^^ R) ≠ 0)).map
                      (fun I => (1124 + I, (-1 : Int))) := by
                  exact erdos1011_filterMap_if_none_some _ _ _
                rw [h1, erdos1011_rowSum_map_cover _ (-1)]
                ring
              rw [hcovsum,
                erdos1011_rowSum_map_edge _ (-1) (fun e he =>
                  hcand e (List.mem_filter.mp he).1),
                erdos1011_rowSum_map_killed _ (fun _ => 1)
                  (fun I hI => huniv I
                    (List.mem_filter.mp
                      (List.mem_filter.mp hI).1).1)]
              have hsplit :
                  ((((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filter
                    (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).map
                    (fun I => (1 : Int) *
                      erdos1011LPKilled s ell E I)).sum =
                  ((((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filter
                    (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).length :
                    Int) -
                  ((((erdos1011CapUniverse s ell alpha).filter
                      (fun I => erdos1011IsRainbowMask s I
                        col)).filter
                    (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).map
                    (fun I => 1 -
                      erdos1011LPKilled s ell E I)).sum := by
                have hlen :
                    ((((erdos1011CapUniverse s ell alpha).filter
                        (fun I => erdos1011IsRainbowMask s I
                          col)).filter
                      (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).map
                      (fun _ => (1 : Int))).sum =
                    ((((erdos1011CapUniverse s ell alpha).filter
                        (fun I => erdos1011IsRainbowMask s I
                          col)).filter
                      (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).length :
                      Int) := by
                  rw [erdos1011_sum_map_one_int]
                rw [← hlen, ← erdos1011_sum_map_sub_int]
                congr 1
                apply List.map_congr_left <;> intro I _ <;> ring
              omega
            · intro p hp
              rw [List.mem_append, List.mem_append] at hp
              obtain (hp | hp) | hp := hp
              · obtain ⟨I, hI, hsome⟩ := List.mem_filterMap.mp hp
                by_cases hIR : I &&& ((2 ^ s - 1) ^^^ R) = 0
                · rw [if_pos hIR] at hsome
                  exact absurd hsome (by simp)
                · rw [if_neg hIR] at hsome
                  obtain rfl : p = (1124 + I, (-1 : Int)) :=
                    Option.some.inj hsome.symm
                  simp
                  have := huniv I (List.mem_filter.mp hI).1
                  omega
              · simp only [List.mem_map] at hp
                obtain ⟨e, he, rfl⟩ := hp
                have := hcand e (List.mem_filter.mp he).1
                simp
                omega
              · simp only [List.mem_map] at hp
                obtain ⟨I, hI, rfl⟩ := hp
                simp
                have := huniv I
                  (List.mem_filter.mp
                    (List.mem_filter.mp hI).1).1
                omega
        · rw [if_neg hcond] at hsome
          exact absurd hsome (by simp)
    · interval_cases t <;> simp at h

#print axioms erdos1011_lpValuation_satisfies_rows_bounded
