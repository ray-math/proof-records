import ProofLab.Erdos1011S8EqSemanticCore
import ProofLab.Erdos1011S8EqSemanticAux

/- Independent definitions of the original input propositions. -/

def erdos1011S8EqPremise_htri (ell : Nat) (E : Nat → Nat → Bool) : Prop :=
  ∀ a b c : Nat, a < b → b < c → c < 8 →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => E e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int)

def erdos1011S8EqPremise_halpha (ell : Nat) (alpha : Nat) (E : Nat → Nat → Bool) : Prop :=
  ∀ S : Nat, erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧
          S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => E e.1 e.2) : Int)

def erdos1011S8EqPremise_hedge (ell : Nat) (emax : Nat) (E : Nat → Nat → Bool) : Prop :=
  ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell

def erdos1011S8EqPremise_hprice (ell : Nat) (alpha : Nat) (allow : Nat) (R : Nat) (J : Nat) (t : Nat) (E : Nat → Nat → Bool) : Prop :=
  ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * (allow : Int) + 2 * t ≤
        (erdos1011Weight16 J *
          (b + a * erdos1011Weight16
            (erdos1011Outside R J)) : Int) +
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            (1 - erdos1011LPKilled 8 ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int))

def erdos1011S8EqPremise_hj (ell : Nat) (J : Nat) (E : Nat → Nat → Bool) : Prop :=
  ∀ e ∈ erdos1011CandPairs 8 ell,
      J.testBit e.1 → J.testBit e.2 → E e.1 e.2 = false

def erdos1011S8EqPremise_hclose (ell : Nat) (E : Nat → Nat → Bool) : Prop :=
  E 0 (ell - 1) = false

def erdos1011S8EqPremise_hrainbow (ell : Nat) (alpha : Nat) (E : Nat → Nat → Bool) : Prop :=
  ∀ col ∈ erdos1011ColouringLists 8,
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
          (fun I => 1 - erdos1011LPKilled 8 ell E I)).sum

def erdos1011S8EqPremise_hcover (ell : Nat) (alpha : Nat) (R : Nat) (t : Nat) (E : Nat → Nat → Bool) (F : List Nat) : Prop :=
  2 ≤ t →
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
            (fun I => 1 - erdos1011LPKilled 8 ell E I)).sum)

def erdos1011S8EqPremise_hAU (ell : Nat) (alpha : Nat) (A : Finset Nat) : Prop :=
  ∀ I ∈ A, I ∈ erdos1011CapUniverse 8 ell alpha

def erdos1011S8EqPremise_hBU (ell : Nat) (alpha : Nat) (B : Finset Nat) : Prop :=
  ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha

def erdos1011S8EqPremise_hPU (ell : Nat) (alpha : Nat) (P : Finset Nat) : Prop :=
  ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha

def erdos1011S8EqPremise_hPA (A : Finset Nat) (P : Finset Nat) : Prop :=
  P ⊆ A

def erdos1011S8EqPremise_hAind (ell : Nat) (E : Nat → Nat → Bool) (A : Finset Nat) : Prop :=
  ∀ I ∈ A, erdos1011LPKilled 8 ell E I = 0

def erdos1011S8EqPremise_hBind (ell : Nat) (E : Nat → Nat → Bool) (B : Finset Nat) : Prop :=
  ∀ I ∈ B, erdos1011LPKilled 8 ell E I = 0

def erdos1011S8EqPremise_hDC (A : Finset Nat) (B : Finset Nat) : Prop :=
  Erdos1011DegreeCompatible A B

def erdos1011S8EqPremise_hcovA (A : Finset Nat) : Prop :=
  Erdos1011Coverage 8 A

def erdos1011S8EqPremise_hcovB (B : Finset Nat) : Prop :=
  Erdos1011Coverage 8 B

def erdos1011S8EqPremise_hrainbowA (ell : Nat) (alpha : Nat) (E : Nat → Nat → Bool) (A : Finset Nat) : Prop :=
  ∀ col ∈ erdos1011ColouringLists 8,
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
            erdos1011IsRainbowMask 8 I col = true)).card : Int)

def erdos1011S8EqPremise_hrainbowB (ell : Nat) (alpha : Nat) (E : Nat → Nat → Bool) (B : Finset Nat) : Prop :=
  ∀ col ∈ erdos1011ColouringLists 8,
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
            erdos1011IsRainbowMask 8 I col = true)).card : Int)

def erdos1011S8EqPremise_hdom (J : Nat) (B : Finset Nat) (P : Finset Nat) : Prop :=
  ∀ J' ∈ B,
      erdos1011Weight16 J' ≤ erdos1011CrossCount P J'

def erdos1011S8EqPremise_hPmin (R : Nat) (B : Finset Nat) (P : Finset Nat) : Prop :=
  ∀ I ∈ P, ∃ K ∈ B,
      K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧ I &&& K ≠ 0

def erdos1011S8EqPremise_hBcovR (R : Nat) (B : Finset Nat) : Prop :=
  ∀ v : Nat, v < 8 → R.testBit v = true →
      ∃ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧
        K.testBit v = true

def erdos1011S8EqPremise_hnonTight (R : Nat) (B : Finset Nat) (P : Finset Nat) : Prop :=
  ∀ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0 →
      erdos1011Weight16 K < erdos1011CrossCount P K

def erdos1011S8EqPremise_hqcrit (ell : Nat) (alpha : Nat) (R : Nat) (E : Nat → Nat → Bool) (B : Finset Nat) (P : Finset Nat) : Prop :=
  ∀ col ∈ erdos1011ColouringLists 8,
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
          Int)

def erdos1011S8EqPremise_hcontra (ell : Nat) (allow : Nat) (E : Nat → Nat → Bool) (A : Finset Nat) (B : Finset Nat) : Prop :=
  (allow : Int) + 1 ≤ (ell : Int) +
        ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int) + erdos1011Surplus A B

def erdos1011S8EqPremise_hJB (J : Nat) (B : Finset Nat) : Prop :=
  J ∈ B

def erdos1011S8EqPremise_hW (W : Nat) (P : Finset Nat) : Prop :=
  erdos1011Weight P ≤ W

def erdos1011S8EqPremise_hexc_le (smax : Nat) (B : Finset Nat) (P : Finset Nat) : Prop :=
  ∀ K, erdos1011S8EqExcVal P B K ≤ smax

def erdos1011S8EqPremise_hsingcap (R : Nat) (J : Nat) (P : Finset Nat) : Prop :=
  ∀ v : Nat, v < 8 → R.testBit v = true →
      ¬ J.testBit v = true →
      ((P.filter (fun I => I.testBit v = true)).card : Int) ≤
        erdos1011Weight16 J

def erdos1011S8EqPremise_hpriceW (ell : Nat) (alpha : Nat) (R : Nat) (J : Nat) (E : Nat → Nat → Bool) (P : Finset Nat) : Prop :=
  ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * erdos1011Weight P ≤
        (erdos1011Row (erdos1011CapUniverse 8 ell alpha) R J a b :
          Int) -
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            erdos1011LPKilled 8 ell E I)).sum
