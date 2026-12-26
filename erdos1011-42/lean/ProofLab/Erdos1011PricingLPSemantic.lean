import ProofLab.Erdos1011PricingLP

/- Erdős #1011 LP 대표 행 인증서의 배정 접합 (2026-12-20).

간선 지시함수 E와 cover 족 F에서 LP 배정을 만들고, 행 가족별
부등식 가정 아래 모든 LP 행을 만족함을 보인다. 그래프 가정에서
가족별 부등식을 뽑는 단계와 대표 행 수송, 갈래 조립은 후속이다. -/

/-- E/F에서 만든 LP 배정. 코드 규약은 Erdos1011PricingLP 참조. -/
def erdos1011LPValuation (s ell : Nat) (E : Nat → Nat → Bool)
    (F : List Nat) (j : Nat) : Int :=
  if j < 100 then
    if E (j / 10) (j % 10) then 1 else 0
  else if j < 1124 then
    if (erdos1011CandPairs s ell).any (fun e =>
        (j - 100).testBit e.1 && (j - 100).testBit e.2 &&
          E e.1 e.2) then 1 else 0
  else
    if (j - 1124) ∈ F then 1 else 0

theorem erdos1011_lpValuation_bounds {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} :
    ∀ j, j < 2148 →
      0 ≤ erdos1011LPValuation s ell E F j ∧
        erdos1011LPValuation s ell E F j ≤ 1 := by
  intro j _
  unfold erdos1011LPValuation
  split <;> split <;> omega

theorem erdos1011_lpValuation_edge {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {i j : Nat}
    (hi : i < 10) (hj : j < 10) :
    erdos1011LPValuation s ell E F (10 * i + j) =
      if E i j then 1 else 0 := by
  unfold erdos1011LPValuation
  have hlt : 10 * i + j < 100 := by omega
  rw [if_pos hlt]
  have hdiv : (10 * i + j) / 10 = i := by omega
  have hmod : (10 * i + j) % 10 = j := by omega
  rw [hdiv, hmod]

theorem erdos1011_lpValuation_killed {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {I : Nat}
    (hI : I < 1024) :
    erdos1011LPValuation s ell E F (100 + I) =
      if (erdos1011CandPairs s ell).any (fun e =>
          I.testBit e.1 && I.testBit e.2 && E e.1 e.2)
      then 1 else 0 := by
  unfold erdos1011LPValuation
  have h1 : ¬ 100 + I < 100 := by omega
  have h2 : 100 + I < 1124 := by omega
  rw [if_neg h1, if_pos h2]
  congr 2
  simp

theorem erdos1011_lpValuation_cover {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {I : Nat} :
    erdos1011LPValuation s ell E F (1124 + I) =
      if I ∈ F then 1 else 0 := by
  unfold erdos1011LPValuation
  have h1 : ¬ 1124 + I < 100 := by omega
  have h2 : ¬ 1124 + I < 1124 := by omega
  rw [if_neg h1, if_neg h2]
  simp

#print axioms erdos1011_lpValuation_bounds
#print axioms erdos1011_lpValuation_edge
#print axioms erdos1011_lpValuation_killed
#print axioms erdos1011_lpValuation_cover

/-- 간선 지시변수 합은 E인 쌍의 개수와 같다. -/
theorem erdos1011_sum_edge_indicator {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat}
    (L : List (Nat × Nat))
    (hL : ∀ e ∈ L, e.1 < 10 ∧ e.2 < 10) :
    (L.map (fun e => (1 : Int) *
        erdos1011LPValuation s ell E F (10 * e.1 + e.2))).sum =
      (L.countP (fun e => E e.1 e.2) : Int) := by
  induction L with
  | nil => simp
  | cons e L ih =>
      have he := hL e (by simp)
      have hrest : ∀ e ∈ L, e.1 < 10 ∧ e.2 < 10 :=
        fun e he => hL e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [ih hrest,
        erdos1011_lpValuation_edge he.1 he.2]
      cases hE : E e.1 e.2 <;> simp [hE]
      omega

#print axioms erdos1011_sum_edge_indicator

/- ## 행 만족 접합 (2026-12-20 정정 인코딩 기준)

간선 지시 E(닫는 사이클 간선 (0,ℓ-1)에서는 false로 둔 것)와
cover 족 F가 아래 가족별 조건을 만족하면, LP 배정은 모든 행을
만족하고 계수 인덱스도 범위 안에 있다. 그래프/족에서 가족별
조건을 뽑는 단계(대표 행 수송, 케이스 분해 포함)는 후속이다. -/

/-- Bool 지시값. -/
def erdos1011LPInd (b : Bool) : Int := if b then 1 else 0

/-- I가 후보 간선을 포함하는가 (k_I 값). -/
def erdos1011LPKilled (s ell : Nat) (E : Nat → Nat → Bool)
    (I : Nat) : Int :=
  erdos1011LPInd ((erdos1011CandPairs s ell).any (fun e =>
    I.testBit e.1 && I.testBit e.2 && E e.1 e.2))

theorem erdos1011_mem_candPairs {s ell : Nat} {e : Nat × Nat}
    (he : e ∈ erdos1011CandPairs s ell) :
    e.1 < e.2 ∧ e.2 < s ∧
      erdos1011IsCyclePair ell e.1 e.2 = false := by
  unfold erdos1011CandPairs at he
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, hsome⟩ := List.mem_filterMap.mp he
  rw [List.mem_range] at hi hj
  by_cases hcond : i < j && !erdos1011IsCyclePair ell i j
  · rw [if_pos hcond] at hsome
    obtain ⟨rfl, rfl⟩ : e.1 = i ∧ e.2 = j := by
      injection hsome with h
      exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true] at hcond
    exact ⟨hcond.1, hj, by simpa using hcond.2⟩
  · rw [if_neg hcond] at hsome
    exact absurd hsome (by simp)

theorem erdos1011_mem_capUniverse {s ell alpha I : Nat}
    (hI : I ∈ erdos1011CapUniverse s ell alpha) :
    I < 2 ^ s ∧ I ≠ 0 ∧ erdos1011Weight16 I ≤ alpha := by
  unfold erdos1011CapUniverse at hI
  obtain ⟨hIlt, hcond⟩ := List.mem_filter.mp hI
  rw [List.mem_range] at hIlt
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hcond
  exact ⟨hIlt, hcond.1.1, hcond.1.2⟩

theorem erdos1011_rowSum_append (l₁ l₂ : List (Nat × Int))
    (x : Nat → Int) :
    ((l₁ ++ l₂).map fun p => p.2 * x p.1).sum =
      (l₁.map fun p => p.2 * x p.1).sum +
        (l₂.map fun p => p.2 * x p.1).sum := by
  rw [List.map_append, List.sum_append]

theorem erdos1011_rowSum_map_edge {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat}
    (L : List (Nat × Nat)) (c : Int)
    (hL : ∀ e ∈ L, e.1 < 10 ∧ e.2 < 10) :
    ((L.map fun e => (10 * e.1 + e.2, c)).map
        fun p => p.2 * erdos1011LPValuation s ell E F p.1).sum =
      c * (L.countP (fun e => E e.1 e.2) : Int) := by
  induction L with
  | nil => simp
  | cons e L ih =>
      have he := hL e (by simp)
      have hrest : ∀ e ∈ L, e.1 < 10 ∧ e.2 < 10 :=
        fun e he => hL e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [ih hrest, erdos1011_lpValuation_edge he.1 he.2]
      cases hE : E e.1 e.2 <;> simp [hE] <;> ring

theorem erdos1011_rowSum_map_killed {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat}
    (L : List Nat) (c : Nat → Int)
    (hL : ∀ I ∈ L, I < 1024) :
    ((L.map fun I => (100 + I, c I)).map
        fun p => p.2 * erdos1011LPValuation s ell E F p.1).sum =
      (L.map fun I => c I * erdos1011LPKilled s ell E I).sum := by
  induction L with
  | nil => simp
  | cons I L ih =>
      have hI := hL I (by simp)
      have hrest : ∀ I ∈ L, I < 1024 :=
        fun I hI => hL I (List.mem_cons_of_mem _ hI)
      simp only [List.map_cons, List.sum_cons]
      rw [ih hrest, erdos1011_lpValuation_killed hI]
      rfl

theorem erdos1011_rowSum_map_cover {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat}
    (L : List Nat) (c : Int) :
    ((L.map fun I => (1124 + I, c)).map
        fun p => p.2 * erdos1011LPValuation s ell E F p.1).sum =
      c * (L.countP (fun I => I ∈ F) : Int) := by
  induction L with
  | nil => simp
  | cons I L ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [ih, erdos1011_lpValuation_cover]
      by_cases hI : I ∈ F <;> simp [hI] <;> ring

theorem erdos1011_rowSum_filterMap_price {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat}
    (L : List Nat) (ex : Nat → Nat)
    (hL : ∀ I ∈ L, I < 1024) :
    ((L.filterMap (fun I =>
        if ex I = 0 then none
        else some (100 + I, (ex I : Int)))).map
        fun p => p.2 * erdos1011LPValuation s ell E F p.1).sum =
      (L.map fun I =>
        (ex I : Int) * erdos1011LPKilled s ell E I).sum := by
  induction L with
  | nil => simp
  | cons I L ih =>
      have hI := hL I (by simp)
      have hrest : ∀ I ∈ L, I < 1024 :=
        fun I hI => hL I (List.mem_cons_of_mem _ hI)
      by_cases hex : ex I = 0
      · simp [List.filterMap_cons, hex, ih hrest]
      · simp [List.filterMap_cons, hex, ih hrest,
          erdos1011_lpValuation_killed hI, erdos1011LPKilled,
          erdos1011LPInd]

theorem erdos1011_countP_pos_of_mem {α : Type} {p : α → Bool}
    {L : List α} {e : α} (he : e ∈ L) (hp : p e = true) :
    0 < L.countP p := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
      simp only [List.countP_cons]
      by_cases ha : a = e
      · subst ha
        rw [hp]
        simp
      · have he' : e ∈ L := by
          cases List.mem_cons.mp he with
          | inl h => exact absurd h.symm ha
          | inr h => exact h
        have := ih he'
        split <;> omega

theorem erdos1011_sum_map_sub_int {α : Type} (L : List α)
    (f g : α → Int) :
    (L.map (fun I => f I - g I)).sum =
      (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

theorem erdos1011_sum_map_natCast_int {α : Type} (L : List α)
    (f : α → Nat) :
    (L.map (fun I => (f I : Int))).sum =
      ((L.map f).sum : Int) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp

theorem erdos1011_sum_map_one_int {α : Type} (L : List α) :
    (L.map (fun _ => (1 : Int))).sum = (L.length : Int) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      simp
      ring


theorem erdos1011_rowSum_filterMap_edge {s ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat}
    (L : List (Nat × Nat)) (cond : Nat × Nat → Bool) (c : Int)
    (hL : ∀ e ∈ L, e.1 < 10 ∧ e.2 < 10) :
    ((L.filterMap (fun e =>
        if cond e then none
        else some (10 * e.1 + e.2, c))).map
        fun p => p.2 * erdos1011LPValuation s ell E F p.1).sum =
      c * ((L.filter (fun e => !cond e)).countP
        (fun e => E e.1 e.2) : Int) := by
  induction L with
  | nil => simp
  | cons e L ih =>
      have he := hL e (by simp)
      have hrest : ∀ e ∈ L, e.1 < 10 ∧ e.2 < 10 :=
        fun e he => hL e (List.mem_cons_of_mem _ he)
      cases hcond : cond e with
      | true =>
          simp [List.filterMap_cons, List.filter_cons, hcond,
            ih hrest]
      | false =>
          simp [List.filterMap_cons, List.filter_cons, hcond,
            ih hrest, erdos1011_lpValuation_edge he.1 he.2]
          cases hE : E e.1 e.2 <;> simp [hE] <;> ring


theorem erdos1011_filterMap_if_none_some {α β : Type}
    (L : List α) (cond : α → Prop) [DecidablePred cond]
    (f : α → β) :
    L.filterMap (fun I => if cond I then none else some (f I)) =
      (L.filter (fun I => ¬cond I)).map f := by
  induction L with
  | nil => simp
  | cons a L ih =>
      by_cases ha : cond a <;> simp [ha, ih]


/-- 가족별 조건 아래 LP 배정은 모든 행을 만족한다. -/
theorem erdos1011_lpValuation_satisfies_rows
    {s ell alpha allow emax ext R J t : Nat}
    (hs : s ≤ 10) (hell : 5 ≤ ell) (hells : ell ≤ s)
    {E : Nat → Nat → Bool} {F : List Nat}
    (htri : ∀ a b c : Nat, a < b → b < c → c < s →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => E e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int))
    (halpha : ∀ S : Nat, erdos1011Weight16 S = alpha + 1 →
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
        have h1 := halpha S hcond.1 (by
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

#print axioms erdos1011_lpValuation_satisfies_rows
