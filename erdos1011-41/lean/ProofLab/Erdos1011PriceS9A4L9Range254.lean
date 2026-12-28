import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range254Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range254Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 4, 2, 28⟩,
  ⟨254, 4, 4, 4, 28⟩,
  ⟨254, 8, 4, 4, 28⟩,
  ⟨254, 10, 3, 5, 50⟩,
  ⟨254, 16, 4, 4, 28⟩,
  ⟨254, 18, 3, 4, 50⟩,
  ⟨254, 20, 3, 5, 50⟩,
  ⟨254, 32, 4, 4, 28⟩,
  ⟨254, 34, 3, 4, 50⟩,
  ⟨254, 36, 3, 5, 50⟩,
  ⟨254, 40, 3, 5, 50⟩,
  ⟨254, 42, 3, 6, 63⟩,
  ⟨254, 64, 4, 4, 28⟩,
  ⟨254, 66, 3, 5, 50⟩,
  ⟨254, 68, 3, 5, 50⟩,
  ⟨254, 72, 3, 5, 50⟩,
  ⟨254, 74, 3, 6, 63⟩,
  ⟨254, 80, 3, 5, 50⟩,
  ⟨254, 82, 3, 6, 63⟩,
  ⟨254, 84, 3, 6, 64⟩,
  ⟨254, 128, 4, 2, 28⟩,
  ⟨254, 130, 3, 4, 48⟩,
  ⟨254, 132, 3, 5, 50⟩,
  ⟨254, 136, 3, 4, 50⟩,
  ⟨254, 138, 3, 5, 62⟩,
  ⟨254, 144, 3, 4, 50⟩,
  ⟨254, 146, 3, 5, 62⟩,
  ⟨254, 148, 3, 6, 63⟩,
  ⟨254, 160, 3, 5, 50⟩,
  ⟨254, 162, 3, 5, 62⟩,
  ⟨254, 164, 3, 6, 63⟩,
  ⟨254, 168, 3, 6, 63⟩,
  ⟨254, 170, 3, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range254Keys : erdos1011PriceS9A4L9Range254Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range254Domain 254 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range254Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range254Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range254 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range254Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range254Keys erdos1011PriceS9A4L9Range254Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range254
