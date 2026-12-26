import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range237Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range237Table : List Erdos1011PriceWitness := [
  ⟨237, 1, 6, 2, 40⟩,
  ⟨237, 4, 6, 4, 42⟩,
  ⟨237, 5, 6, 4, 66⟩,
  ⟨237, 8, 6, 4, 42⟩,
  ⟨237, 9, 6, 4, 66⟩,
  ⟨237, 32, 6, 6, 42⟩,
  ⟨237, 33, 6, 6, 66⟩,
  ⟨237, 36, 6, 6, 68⟩,
  ⟨237, 37, 5, 6, 82⟩,
  ⟨237, 40, 6, 6, 68⟩,
  ⟨237, 41, 5, 6, 82⟩,
  ⟨237, 64, 6, 6, 42⟩,
  ⟨237, 65, 6, 6, 66⟩,
  ⟨237, 68, 6, 6, 68⟩,
  ⟨237, 69, 5, 6, 82⟩,
  ⟨237, 72, 6, 6, 68⟩,
  ⟨237, 73, 5, 6, 82⟩,
  ⟨237, 96, 4, 8, 64⟩,
  ⟨237, 97, 4, 8, 76⟩,
  ⟨237, 100, 4, 8, 76⟩,
  ⟨237, 101, 4, 8, 82⟩,
  ⟨237, 104, 4, 8, 76⟩,
  ⟨237, 105, 4, 8, 82⟩,
  ⟨237, 128, 6, 6, 42⟩,
  ⟨237, 129, 6, 6, 66⟩,
  ⟨237, 132, 6, 6, 68⟩,
  ⟨237, 133, 5, 6, 82⟩,
  ⟨237, 136, 6, 6, 68⟩,
  ⟨237, 137, 5, 6, 82⟩,
  ⟨237, 160, 4, 8, 64⟩,
  ⟨237, 161, 4, 8, 76⟩,
  ⟨237, 164, 4, 8, 76⟩,
  ⟨237, 165, 4, 8, 82⟩,
  ⟨237, 168, 4, 8, 76⟩,
  ⟨237, 169, 4, 8, 82⟩,
  ⟨237, 192, 4, 8, 64⟩,
  ⟨237, 193, 4, 8, 76⟩,
  ⟨237, 196, 4, 8, 76⟩,
  ⟨237, 197, 4, 8, 82⟩,
  ⟨237, 200, 4, 8, 76⟩,
  ⟨237, 201, 4, 8, 82⟩,
  ⟨237, 224, 3, 10, 68⟩,
  ⟨237, 225, 0, 10, 72⟩,
  ⟨237, 228, 2, 10, 68⟩,
  ⟨237, 229, 0, 10, 66⟩,
  ⟨237, 232, 2, 10, 68⟩,
  ⟨237, 233, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range237Keys : erdos1011PriceS9A5L5Range237Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range237Domain 237 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range237Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range237Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range237 {R J : Nat}
    (hR : 237 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range237Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range237Keys erdos1011PriceS9A5L5Range237Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range237
