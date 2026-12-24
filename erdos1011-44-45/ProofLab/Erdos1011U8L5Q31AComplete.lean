import ProofLab.Erdos1011U8L5Q31ABatch0
import ProofLab.Erdos1011U8L5Q31ABatch1
import ProofLab.Erdos1011U8L5Q31ABatch2
import ProofLab.Erdos1011U8L5Q31ABatch3


/- s=8, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU8L5Q31A {r j : Nat} (hr : r < 256)
    (hj : j ∈ erdos1011UnivU8L5Q31A) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU8L5Q31A ∨
    (r, j) ∈ erdos1011BadU8L5Q31A ∨
      erdos1011Row erdos1011UnivU8L5Q31A r j
        (erdos1011PricesU8L5Q31A (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU8L5Q31A (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 8 31 r := by
  have hcases : (0 ≤ r ∧ r < 0+126) ∨
      (126 ≤ r ∧ r < 126+80) ∨
      (206 ≤ r ∧ r < 206+33) ∨
      (239 ≤ r ∧ r < 239+17) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q31A_eq
      (fun i hi => erdos1011_univU8L5Q31A_lt hi)
      erdos1011_univU8L5Q31A_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q31A_eq
      (fun i hi => erdos1011_univU8L5Q31A_lt hi)
      erdos1011_univU8L5Q31A_complete_126 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q31A_eq
      (fun i hi => erdos1011_univU8L5Q31A_lt hi)
      erdos1011_univU8L5Q31A_complete_206 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q31A_eq
      (fun i hi => erdos1011_univU8L5Q31A_lt hi)
      erdos1011_univU8L5Q31A_complete_239 h (by omega) hj hjr

#print axioms erdos1011_completeU8L5Q31A
