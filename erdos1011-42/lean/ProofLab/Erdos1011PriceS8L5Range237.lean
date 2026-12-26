import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range237Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range237Table : List Erdos1011PriceWitness := [
  ⟨237, 1, 4, 0, 28⟩,
  ⟨237, 4, 4, 2, 30⟩,
  ⟨237, 5, 4, 2, 46⟩,
  ⟨237, 8, 4, 2, 30⟩,
  ⟨237, 9, 4, 2, 46⟩,
  ⟨237, 32, 4, 4, 30⟩,
  ⟨237, 33, 4, 4, 46⟩,
  ⟨237, 36, 4, 4, 48⟩,
  ⟨237, 37, 3, 5, 58⟩,
  ⟨237, 40, 4, 4, 48⟩,
  ⟨237, 41, 3, 5, 58⟩,
  ⟨237, 64, 4, 4, 30⟩,
  ⟨237, 65, 4, 4, 46⟩,
  ⟨237, 68, 4, 4, 48⟩,
  ⟨237, 69, 3, 5, 58⟩,
  ⟨237, 72, 4, 4, 48⟩,
  ⟨237, 73, 3, 5, 58⟩,
  ⟨237, 96, 3, 6, 46⟩,
  ⟨237, 97, 3, 6, 55⟩,
  ⟨237, 100, 2, 8, 54⟩,
  ⟨237, 101, 2, 8, 60⟩,
  ⟨237, 104, 2, 8, 54⟩,
  ⟨237, 105, 2, 8, 60⟩,
  ⟨237, 128, 4, 4, 30⟩,
  ⟨237, 129, 4, 4, 46⟩,
  ⟨237, 132, 4, 4, 48⟩,
  ⟨237, 133, 3, 5, 58⟩,
  ⟨237, 136, 4, 4, 48⟩,
  ⟨237, 137, 3, 5, 58⟩,
  ⟨237, 160, 3, 6, 46⟩,
  ⟨237, 161, 3, 6, 55⟩,
  ⟨237, 164, 2, 8, 54⟩,
  ⟨237, 165, 2, 8, 60⟩,
  ⟨237, 168, 2, 8, 54⟩,
  ⟨237, 169, 2, 8, 60⟩,
  ⟨237, 192, 3, 6, 46⟩,
  ⟨237, 193, 3, 6, 55⟩,
  ⟨237, 196, 2, 8, 54⟩,
  ⟨237, 197, 2, 8, 60⟩,
  ⟨237, 200, 2, 8, 54⟩,
  ⟨237, 201, 2, 8, 60⟩,
  ⟨237, 224, 2, 8, 48⟩,
  ⟨237, 225, 0, 10, 52⟩,
  ⟨237, 228, 0, 10, 52⟩,
  ⟨237, 229, 0, 8, 56⟩,
  ⟨237, 232, 0, 10, 52⟩,
  ⟨237, 233, 0, 8, 56⟩]

theorem erdos1011PriceS8L5Range237Keys : erdos1011PriceS8L5Range237Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range237Domain 237 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range237Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range237Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range237 {R J : Nat}
    (hR : 237 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range237Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range237Keys erdos1011PriceS8L5Range237Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range237
