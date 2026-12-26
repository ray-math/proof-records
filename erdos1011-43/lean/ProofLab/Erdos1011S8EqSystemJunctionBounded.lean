import ProofLab.Erdos1011S8EqSemanticCompactBounded
import ProofLab.Erdos1011S8EqSemantic
import ProofLab.Erdos1011S8EqSemanticPremises
import ProofLab.Erdos1011S8EqPrice
import ProofLab.Erdos1011S8EqLeaf

/- Draft: consume a complete typed row-system contradiction rather than an individual leaf. Graph/family condition extraction remains separate. -/

theorem erdos1011_s8eq_false_of_bounded_conditions_and_system
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (htri : erdos1011S8EqPremise_htri ell E)
    (halpha : erdos1011S8EqPremise_halphaBounded ell alpha E)
    (hedge : erdos1011S8EqPremise_hedge ell emax E)
    (hprice : erdos1011S8EqPremise_hprice ell alpha allow R J t E)
    (hj : erdos1011S8EqPremise_hj ell J E)
    (hclose : erdos1011S8EqPremise_hclose ell E)
    (hrainbow : erdos1011S8EqPremise_hrainbow ell alpha E)
    (hcover : erdos1011S8EqPremise_hcover ell alpha R t E F)
    (hAU : erdos1011S8EqPremise_hAU ell alpha A)
    (hBU : erdos1011S8EqPremise_hBU ell alpha B)
    (hPU : erdos1011S8EqPremise_hPU ell alpha P)
    (hPA : erdos1011S8EqPremise_hPA A P)
    (hAind : erdos1011S8EqPremise_hAind ell E A)
    (hBind : erdos1011S8EqPremise_hBind ell E B)
    (hDC : erdos1011S8EqPremise_hDC A B)
    (hcovA : erdos1011S8EqPremise_hcovA A)
    (hcovB : erdos1011S8EqPremise_hcovB B)
    (hrainbowA : erdos1011S8EqPremise_hrainbowA ell alpha E A)
    (hrainbowB : erdos1011S8EqPremise_hrainbowB ell alpha E B)
    (hdom : erdos1011S8EqPremise_hdom J B P)
    (hPmin : erdos1011S8EqPremise_hPmin R B P)
    (hBcovR : erdos1011S8EqPremise_hBcovR R B)
    (hnonTight : erdos1011S8EqPremise_hnonTight R B P)
    (hqcrit : erdos1011S8EqPremise_hqcrit ell alpha R E B P)
    (hcontra : erdos1011S8EqPremise_hcontra ell allow E A B)
    (hJB : erdos1011S8EqPremise_hJB J B)
    (hsingcap : erdos1011S8EqPremise_hsingcap R J P)
    (hpriceW : erdos1011S8EqPremise_hpriceW ell alpha R J E P)
    (hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 ell alpha) R J a b :
        Int) ≤ 2 * W + 1)
    (hsmax : W + emax ≤ allow + 1 + smax)
    (hclosed : ∀ x : Nat → Int,
      (∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax, r.Satisfies x) →
      (∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤
        (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1)) →
      (∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax,
        ∀ p ∈ r.coeffs, p.1 < 4096) → False) :
    False := by
  have hW : erdos1011Weight P ≤ W :=
    erdos1011_s8eq_weight_le_of_priceW hpriceW hWval
  have hedge' : (ell : Int) +
      ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ emax := by
    have hh : ((erdos1011CandPairs 8 ell).countP (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell := hedge
    omega
  have hexc_le : ∀ K, erdos1011S8EqExcVal P B K ≤ smax :=
    erdos1011_s8eq_exc_le hPA hDC.1 hdom hW hedge' hcontra hsmax
  have hrows := erdos1011_s8eqValuation_satisfies_rows_compactBounded
    hell5 hell8 htri halpha hedge hprice hj hclose hrainbow hcover
    hAU hBU hPU hPA hAind hBind hDC hcovA hcovB hrainbowA hrainbowB
    hdom hPmin hBcovR hnonTight hqcrit hcontra hJB hW hexc_le
    hsingcap hpriceW
  exact hclosed (erdos1011S8EqValuation ell E F A B P)
    (fun r hr => (hrows r hr).1)
    (erdos1011_s8eqValuation_bounds (erdos1011_s8eqExcVal_nonneg hdom) hexc_le)
    (fun r hr => (hrows r hr).2)

#print axioms erdos1011_s8eq_false_of_bounded_conditions_and_system
