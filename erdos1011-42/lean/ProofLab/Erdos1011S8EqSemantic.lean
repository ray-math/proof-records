import ProofLab.Erdos1011S8EqSemanticExpanded

/- Original public theorem header, preserved verbatim below for source audit.
   Elaborating all its binders together timed out even with True as conclusion.
   Expanded module kernel-checks the proof against the same raw Pi domains;
   export under the original name using exactly that checked type.

theorem erdos1011_s8eqValuation_satisfies_rows
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (htri : ∀ a b c : Nat, a < b → b < c → c < 8 →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => E e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int))
    (halpha : ∀ S : Nat, erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧
          S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => E e.1 e.2) : Int))
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hprice : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * (allow : Int) + 2 * t ≤
        (erdos1011Weight16 J *
          (b + a * erdos1011Weight16
            (erdos1011Outside R J)) : Int) +
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            (1 - erdos1011LPKilled 8 ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int)))
    (hj : ∀ e ∈ erdos1011CandPairs 8 ell,
      J.testBit e.1 → J.testBit e.2 → E e.1 e.2 = false)
    (hclose : E 0 (ell - 1) = false)
    (hrainbow : ∀ col ∈ erdos1011ColouringLists 8,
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
        (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => erdos1011IsRainbowMask 8 I col)).map
          (fun I => 1 - erdos1011LPKilled 8 ell E I)).sum)
    (hcover : 2 ≤ t →
      (((erdos1011CoverCandidates 8 ell alpha R).countP
          (fun I => I ∈ F) : Int) ≤ (t : Int) - 1) ∧
      (∀ I ∈ erdos1011CoverCandidates 8 ell alpha R,
        I ∈ F → erdos1011LPKilled 8 ell E I = 0) ∧
      (∀ v : Nat, v < 8 → ¬ R.testBit v →
        ∃ I ∈ erdos1011CoverCandidates 8 ell alpha R,
          I ∈ F ∧ I.testBit v) ∧
      (∀ col ∈ erdos1011ColouringLists 8,
        ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!)
          = true) →
        (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
          = true) →
        ((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => erdos1011IsRainbowMask 8 I col)) ≠ [] →
        1 ≤ ((((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).filter
            (fun I => I &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0)).countP
              (fun I => I ∈ F) : Int) +
          (((erdos1011CandPairs 8 ell).filter (fun e =>
              col[e.1]! == col[e.2]!)).countP
                (fun e => E e.1 e.2) : Int) +
          ((((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).filter
            (fun I => I &&& ((2 ^ 8 - 1) ^^^ R) = 0)).map
            (fun I => 1 - erdos1011LPKilled 8 ell E I)).sum))
    (hAU : ∀ I ∈ A, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hPA : P ⊆ A)
    (hAind : ∀ I ∈ A, erdos1011LPKilled 8 ell E I = 0)
    (hBind : ∀ I ∈ B, erdos1011LPKilled 8 ell E I = 0)
    (hDC : Erdos1011DegreeCompatible A B)
    (hcovA : Erdos1011Coverage 8 A)
    (hcovB : Erdos1011Coverage 8 B)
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
    (hdom : ∀ J' ∈ B,
      erdos1011Weight16 J' ≤ erdos1011CrossCount P J')
    (hPmin : ∀ I ∈ P, ∃ K ∈ B,
      K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧ I &&& K ≠ 0)
    (hBcovR : ∀ v : Nat, v < 8 → R.testBit v = true →
      ∃ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧
        K.testBit v = true)
    (hnonTight : ∀ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0 →
      erdos1011Weight16 K < erdos1011CrossCount P K)
    (hqcrit : ∀ col ∈ erdos1011ColouringLists 8,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
        = true) →
      (((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => erdos1011IsRainbowMask 8 I col)).filter
        (fun K => K &&& ((2 ^ 8 - 1) ^^^ R) = 0)) = [] →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => E e.1 e.2) : Int) +
        (((B.filter (fun K =>
            erdos1011Weight16 K < erdos1011CrossCount P K)).filter
          (fun I => erdos1011IsRainbowMask 8 I col = true)).card :
          Int))
    (hcontra : (allow : Int) + 1 ≤ (ell : Int) +
        ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int) + erdos1011Surplus A B)
    (hJB : J ∈ B)
    (hW : erdos1011Weight P ≤ W)
    (hexc_le : ∀ K, erdos1011S8EqExcVal P B K ≤ smax)
    (hsingcap : ∀ v : Nat, v < 8 → R.testBit v = true →
      ¬ J.testBit v = true →
      ((P.filter (fun I => I.testBit v = true)).card : Int) ≤
        erdos1011Weight16 J)
    (hpriceW : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * erdos1011Weight P ≤
        (erdos1011Row (erdos1011CapUniverse 8 ell alpha) R J a b :
          Int) -
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            erdos1011LPKilled 8 ell E I)).sum) :
    ∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096
-/

open Lean Elab Command

run_cmd do
  let info ← getConstInfo `erdos1011_s8eqValuation_satisfies_rows_expanded
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := `erdos1011_s8eqValuation_satisfies_rows
    levelParams := info.levelParams
    type := info.type
    value := mkConst info.name (info.levelParams.map Level.param) })
  let exported ← getConstInfo `erdos1011_s8eqValuation_satisfies_rows
  unless exported.type == info.type do
    throwError "Exported type differs from the expanded original premises"

#print axioms erdos1011_s8eqValuation_satisfies_rows
#print axioms erdos1011_s8eqValuation_bounds
#print axioms erdos1011_s8eq_exc_le
#print axioms erdos1011_s8eq_weight_le_of_priceW
