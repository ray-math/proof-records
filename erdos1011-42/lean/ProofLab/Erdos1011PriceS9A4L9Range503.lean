import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range503Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range503Table : List Erdos1011PriceWitness := [
  ⟨503, 1, 3, 3, 30⟩,
  ⟨503, 2, 3, 3, 30⟩,
  ⟨503, 4, 3, 1, 29⟩,
  ⟨503, 5, 3, 3, 49⟩,
  ⟨503, 16, 3, 1, 29⟩,
  ⟨503, 17, 3, 3, 49⟩,
  ⟨503, 18, 3, 3, 49⟩,
  ⟨503, 20, 3, 3, 49⟩,
  ⟨503, 21, 3, 4, 66⟩,
  ⟨503, 32, 3, 3, 30⟩,
  ⟨503, 33, 3, 4, 51⟩,
  ⟨503, 34, 2, 6, 50⟩,
  ⟨503, 36, 3, 3, 49⟩,
  ⟨503, 37, 2, 6, 66⟩,
  ⟨503, 64, 3, 3, 30⟩,
  ⟨503, 65, 3, 4, 50⟩,
  ⟨503, 66, 3, 4, 51⟩,
  ⟨503, 68, 3, 3, 49⟩,
  ⟨503, 69, 3, 4, 66⟩,
  ⟨503, 80, 3, 3, 49⟩,
  ⟨503, 81, 3, 4, 66⟩,
  ⟨503, 82, 2, 6, 66⟩,
  ⟨503, 84, 3, 4, 66⟩,
  ⟨503, 85, 3, 6, 78⟩,
  ⟨503, 128, 3, 3, 30⟩,
  ⟨503, 129, 3, 4, 51⟩,
  ⟨503, 130, 3, 4, 51⟩,
  ⟨503, 132, 3, 3, 49⟩,
  ⟨503, 133, 3, 5, 66⟩,
  ⟨503, 144, 3, 3, 49⟩,
  ⟨503, 145, 3, 5, 66⟩,
  ⟨503, 146, 2, 4, 64⟩,
  ⟨503, 148, 3, 4, 65⟩,
  ⟨503, 149, 3, 6, 78⟩,
  ⟨503, 160, 3, 5, 51⟩,
  ⟨503, 161, 2, 6, 64⟩,
  ⟨503, 162, 2, 6, 60⟩,
  ⟨503, 164, 2, 6, 66⟩,
  ⟨503, 165, 2, 6, 74⟩,
  ⟨503, 256, 3, 3, 30⟩,
  ⟨503, 258, 3, 5, 51⟩,
  ⟨503, 260, 3, 3, 49⟩,
  ⟨503, 272, 3, 3, 49⟩,
  ⟨503, 274, 2, 6, 66⟩,
  ⟨503, 276, 3, 4, 65⟩,
  ⟨503, 288, 3, 4, 51⟩,
  ⟨503, 290, 2, 6, 60⟩,
  ⟨503, 292, 2, 4, 64⟩,
  ⟨503, 320, 3, 4, 51⟩,
  ⟨503, 322, 2, 6, 64⟩,
  ⟨503, 324, 3, 5, 66⟩,
  ⟨503, 336, 3, 5, 66⟩,
  ⟨503, 338, 2, 6, 74⟩,
  ⟨503, 340, 3, 6, 78⟩,
  ⟨504, 8, 4, 4, 32⟩,
  ⟨504, 16, 4, 4, 32⟩,
  ⟨504, 32, 4, 4, 32⟩,
  ⟨504, 40, 4, 6, 50⟩,
  ⟨504, 64, 4, 4, 32⟩,
  ⟨504, 72, 4, 6, 50⟩,
  ⟨504, 80, 4, 6, 50⟩,
  ⟨504, 128, 4, 4, 32⟩,
  ⟨504, 136, 4, 6, 50⟩,
  ⟨504, 144, 4, 6, 50⟩,
  ⟨504, 160, 4, 6, 50⟩,
  ⟨504, 168, 4, 6, 64⟩,
  ⟨504, 256, 4, 4, 32⟩,
  ⟨504, 264, 4, 4, 50⟩,
  ⟨504, 272, 4, 6, 50⟩,
  ⟨504, 288, 4, 6, 50⟩,
  ⟨504, 296, 4, 6, 62⟩,
  ⟨504, 320, 4, 6, 50⟩,
  ⟨504, 328, 4, 6, 62⟩,
  ⟨504, 336, 4, 6, 64⟩]

theorem erdos1011PriceS9A4L9Range503Keys : erdos1011PriceS9A4L9Range503Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range503Domain 503 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range503Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range503Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range503 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 505) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range503Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range503Keys erdos1011PriceS9A4L9Range503Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range503
