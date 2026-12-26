import ProofLab.Erdos1011S8EqSemanticPremises
import ProofLab.Erdos1011S8EqSemanticGroupCombine
import ProofLab.Erdos1011S8EqSemanticPartBaseBounded
import ProofLab.Erdos1011S8EqSemanticPartAk
import ProofLab.Erdos1011S8EqSemanticPartDc
import ProofLab.Erdos1011S8EqSemanticPartCov
import ProofLab.Erdos1011S8EqSemanticPartRain
import ProofLab.Erdos1011S8EqSemanticPartPsub
import ProofLab.Erdos1011S8EqSemanticPartPdom
import ProofLab.Erdos1011S8EqSemanticPartPmin
import ProofLab.Erdos1011S8EqSemanticPartBcov
import ProofLab.Erdos1011S8EqSemanticPartExc
import ProofLab.Erdos1011S8EqSemanticPartQcov
import ProofLab.Erdos1011S8EqSemanticPartQcrit
import ProofLab.Erdos1011S8EqSemanticPartTail
import ProofLab.Erdos1011S8EqSemanticPartSingcap
import ProofLab.Erdos1011S8EqSemanticPartPriceW

def erdos1011S8EqPremise_halphaBounded (ell : Nat) (alpha : Nat) (E : Nat → Nat → Bool) : Prop :=
  ∀ S : Nat, S < 2 ^ 8 → erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧
          S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => E e.1 e.2) : Int)

/-- 가족별 조건 아래 등호 구조 배정은 모든 행을 만족하고
계수 인덱스도 범위 안에 있다. base 행 조건은
erdos1011_lpValuation_satisfies_rows와 같은 형태(s=8, ext=0)이고,
등호 구조 조건은 파일 머리말의 출처 목록 참조. -/
theorem erdos1011_s8eqValuation_satisfies_rows_compactBounded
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
    (hW : erdos1011S8EqPremise_hW W P)
    (hexc_le : erdos1011S8EqPremise_hexc_le smax B P)
    (hsingcap : erdos1011S8EqPremise_hsingcap R J P)
    (hpriceW : erdos1011S8EqPremise_hpriceW ell alpha R J E P) :
    ∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 :=
  erdos1011_s8eq_rows_of_groups ell alpha allow emax R J t W smax
    (fun r => r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
      ∀ p ∈ r.coeffs, p.1 < 4096)
    (erdos1011_s8eqValuation_satisfies_rows_BaseBounded (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 htri halpha hedge hprice hj hclose hrainbow hcover hW)
    (erdos1011_s8eqValuation_satisfies_rows_Ak (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hAind hBind hW)
    (erdos1011_s8eqValuation_satisfies_rows_Dc (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hAU hBU hDC hW)
    (erdos1011_s8eqValuation_satisfies_rows_Cov (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hAU hBU hcovA hcovB hW)
    (erdos1011_s8eqValuation_satisfies_rows_Rain (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hAU hBU hrainbowA hrainbowB hW)
    (erdos1011_s8eqValuation_satisfies_rows_Psub (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hPA hW)
    (erdos1011_s8eqValuation_satisfies_rows_Pdom (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hPU hdom hW)
    (erdos1011_s8eqValuation_satisfies_rows_Pmin (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hBU hPmin hW)
    (erdos1011_s8eqValuation_satisfies_rows_Bcov (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hBU hBcovR hW)
    (erdos1011_s8eqValuation_satisfies_rows_Exc (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hPU hdom hnonTight hW hexc_le)
    (erdos1011_s8eqValuation_satisfies_rows_Qcov (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hBU hcovB hnonTight hW)
    (erdos1011_s8eqValuation_satisfies_rows_Qcrit (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hBU hqcrit hW)
    (erdos1011_s8eqValuation_satisfies_rows_Tail (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hBU hPU hPA hDC hcontra hJB hW)
    (erdos1011_s8eqValuation_satisfies_rows_Singcap (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hPU hW hsingcap)
    (erdos1011_s8eqValuation_satisfies_rows_PriceW (ell := ell) (alpha := alpha) (allow := allow) (emax := emax) (R := R) (J := J) (t := t) (W := W) (smax := smax) (E := E) (F := F) (A := A) (B := B) (P := P)
      hell5 hell8 hedge hPU hW hpriceW)

#print axioms erdos1011_s8eqValuation_satisfies_rows_compactBounded
#print axioms erdos1011_s8eqValuation_bounds
#print axioms erdos1011_s8eq_exc_le
#print axioms erdos1011_s8eq_weight_le_of_priceW
