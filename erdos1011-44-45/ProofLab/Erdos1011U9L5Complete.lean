import ProofLab.Erdos1011U9L5Batch0
import ProofLab.Erdos1011U9L5Batch1
import ProofLab.Erdos1011U9L5Batch2
import ProofLab.Erdos1011U9L5Batch3


/- s=9, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU9L5 {r j : Nat} (hr : r < 512)
    (hj : j ∈ erdos1011UnivU9L5) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU9L5 ∨
    (r, j) ∈ erdos1011BadU9L5 ∨
      erdos1011Row erdos1011UnivU9L5 r j
        (erdos1011PricesU9L5 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU9L5 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 9 47 r := by
  have hcases : (0 ≤ r ∧ r < 0+232) ∨
      (232 ≤ r ∧ r < 232+135) ∨
      (367 ≤ r ∧ r < 367+96) ∨
      (463 ≤ r ∧ r < 463+49) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5_eq
      (fun i hi => erdos1011_univU9L5_lt hi)
      erdos1011_univU9L5_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5_eq
      (fun i hi => erdos1011_univU9L5_lt hi)
      erdos1011_univU9L5_complete_232 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5_eq
      (fun i hi => erdos1011_univU9L5_lt hi)
      erdos1011_univU9L5_complete_367 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5_eq
      (fun i hi => erdos1011_univU9L5_lt hi)
      erdos1011_univU9L5_complete_463 h (by omega) hj hjr

#print axioms erdos1011_completeU9L5
