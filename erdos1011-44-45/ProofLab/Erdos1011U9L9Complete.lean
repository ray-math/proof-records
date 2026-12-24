import ProofLab.Erdos1011U9L9Batch0
import ProofLab.Erdos1011U9L9Batch1
import ProofLab.Erdos1011U9L9Batch2
import ProofLab.Erdos1011U9L9Batch3

/- s=9, ℓ=9 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU9L9 {r j : Nat} (hr : r < 512)
    (hj : j ∈ erdos1011UnivU9L9) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU9L9 ∨
    (r, j) ∈ erdos1011BadU9L9 ∨
      erdos1011Row erdos1011UnivU9L9 r j
        (erdos1011PricesU9L9 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU9L9 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 9 39 r := by
  have hcases : (0 ≤ r ∧ r < 0+190) ∨
      (190 ≤ r ∧ r < 190+128) ∨
      (318 ≤ r ∧ r < 318+106) ∨
      (424 ≤ r ∧ r < 424+88) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L9_eq
      (fun i hi => erdos1011_univU9L9_lt hi)
      erdos1011_univU9L9_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L9_eq
      (fun i hi => erdos1011_univU9L9_lt hi)
      erdos1011_univU9L9_complete_190 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L9_eq
      (fun i hi => erdos1011_univU9L9_lt hi)
      erdos1011_univU9L9_complete_318 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L9_eq
      (fun i hi => erdos1011_univU9L9_lt hi)
      erdos1011_univU9L9_complete_424 h (by omega) hj hjr

#print axioms erdos1011_completeU9L9
