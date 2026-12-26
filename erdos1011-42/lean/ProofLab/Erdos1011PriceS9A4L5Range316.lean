import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range316Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range316Table : List Erdos1011PriceWitness := [
  ⟨316, 4, 8, 6, 40⟩,
  ⟨316, 8, 8, 8, 40⟩,
  ⟨316, 16, 8, 6, 40⟩,
  ⟨316, 20, 6, 8, 64⟩,
  ⟨316, 32, 8, 8, 40⟩,
  ⟨316, 36, 6, 8, 62⟩,
  ⟨316, 40, 6, 8, 60⟩,
  ⟨316, 48, 6, 8, 62⟩,
  ⟨316, 52, 6, 8, 68⟩,
  ⟨316, 256, 8, 8, 40⟩,
  ⟨316, 260, 6, 8, 62⟩,
  ⟨316, 264, 6, 8, 60⟩,
  ⟨316, 272, 6, 8, 62⟩,
  ⟨316, 276, 6, 8, 68⟩,
  ⟨316, 288, 6, 8, 60⟩,
  ⟨316, 292, 6, 8, 66⟩,
  ⟨316, 296, 6, 8, 64⟩,
  ⟨316, 304, 6, 8, 66⟩,
  ⟨316, 308, 6, 8, 60⟩,
  ⟨317, 1, 6, 4, 44⟩,
  ⟨317, 4, 6, 4, 44⟩,
  ⟨317, 5, 6, 6, 70⟩,
  ⟨317, 8, 6, 6, 44⟩,
  ⟨317, 9, 6, 6, 70⟩,
  ⟨317, 16, 6, 6, 44⟩,
  ⟨317, 20, 6, 6, 70⟩,
  ⟨317, 32, 6, 6, 44⟩,
  ⟨317, 33, 6, 6, 70⟩,
  ⟨317, 36, 6, 6, 70⟩,
  ⟨317, 37, 6, 8, 84⟩,
  ⟨317, 40, 6, 8, 68⟩,
  ⟨317, 41, 4, 8, 82⟩,
  ⟨317, 48, 6, 8, 68⟩,
  ⟨317, 52, 4, 8, 82⟩,
  ⟨317, 256, 6, 6, 44⟩,
  ⟨317, 257, 6, 6, 70⟩,
  ⟨317, 260, 6, 6, 70⟩,
  ⟨317, 261, 6, 8, 84⟩,
  ⟨317, 264, 6, 8, 68⟩,
  ⟨317, 265, 4, 8, 82⟩,
  ⟨317, 272, 6, 8, 68⟩,
  ⟨317, 276, 4, 8, 82⟩,
  ⟨317, 288, 6, 8, 68⟩,
  ⟨317, 289, 4, 8, 82⟩,
  ⟨317, 292, 4, 8, 82⟩,
  ⟨317, 293, 4, 8, 84⟩,
  ⟨317, 296, 4, 8, 74⟩,
  ⟨317, 297, 4, 8, 76⟩,
  ⟨317, 304, 4, 8, 74⟩,
  ⟨317, 308, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L5Range316Keys : erdos1011PriceS9A4L5Range316Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range316Domain 316 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range316Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range316Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range316 {R J : Nat}
    (hR : 316 ≤ R ∧ R < 318) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range316Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range316Keys erdos1011PriceS9A4L5Range316Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range316
