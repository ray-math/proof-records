import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range217Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range217Table : List Erdos1011PriceWitness := [
  ⟨217, 1, 6, 4, 30⟩,
  ⟨217, 8, 6, 4, 30⟩,
  ⟨217, 9, 4, 6, 48⟩,
  ⟨217, 16, 6, 6, 30⟩,
  ⟨217, 64, 6, 6, 30⟩,
  ⟨217, 65, 4, 6, 48⟩,
  ⟨217, 72, 4, 6, 48⟩,
  ⟨217, 73, 4, 6, 56⟩,
  ⟨217, 80, 4, 6, 48⟩,
  ⟨217, 128, 6, 6, 30⟩,
  ⟨217, 129, 4, 6, 48⟩,
  ⟨217, 136, 4, 6, 48⟩,
  ⟨217, 137, 4, 6, 56⟩,
  ⟨217, 144, 4, 6, 48⟩,
  ⟨217, 192, 4, 6, 48⟩,
  ⟨217, 193, 4, 8, 56⟩,
  ⟨217, 200, 4, 8, 56⟩,
  ⟨217, 201, 4, 8, 58⟩,
  ⟨217, 208, 3, 8, 56⟩,
  ⟨218, 2, 6, 2, 32⟩,
  ⟨218, 8, 6, 4, 34⟩,
  ⟨218, 10, 6, 4, 52⟩,
  ⟨218, 16, 6, 4, 34⟩,
  ⟨218, 18, 6, 4, 52⟩,
  ⟨218, 64, 6, 6, 34⟩,
  ⟨218, 66, 4, 6, 52⟩,
  ⟨218, 72, 4, 6, 52⟩,
  ⟨218, 74, 4, 6, 60⟩,
  ⟨218, 80, 4, 6, 52⟩,
  ⟨218, 82, 4, 6, 60⟩,
  ⟨218, 128, 6, 6, 34⟩,
  ⟨218, 130, 4, 6, 52⟩,
  ⟨218, 136, 4, 6, 52⟩,
  ⟨218, 138, 4, 6, 60⟩,
  ⟨218, 144, 4, 6, 52⟩,
  ⟨218, 146, 4, 6, 60⟩,
  ⟨218, 192, 4, 8, 46⟩,
  ⟨218, 194, 2, 8, 54⟩,
  ⟨218, 200, 2, 8, 52⟩,
  ⟨218, 202, 2, 8, 54⟩,
  ⟨218, 208, 2, 8, 52⟩,
  ⟨218, 210, 2, 8, 54⟩,
  ⟨219, 1, 4, 4, 32⟩,
  ⟨219, 2, 4, 2, 32⟩,
  ⟨219, 8, 4, 2, 32⟩,
  ⟨219, 9, 4, 4, 50⟩,
  ⟨219, 10, 4, 4, 50⟩,
  ⟨219, 16, 4, 4, 32⟩,
  ⟨219, 18, 4, 4, 50⟩,
  ⟨219, 64, 4, 4, 32⟩,
  ⟨219, 65, 4, 6, 50⟩,
  ⟨219, 66, 4, 4, 50⟩,
  ⟨219, 72, 4, 4, 50⟩,
  ⟨219, 73, 4, 6, 62⟩,
  ⟨219, 74, 4, 6, 62⟩,
  ⟨219, 80, 4, 6, 50⟩,
  ⟨219, 82, 4, 6, 62⟩,
  ⟨219, 128, 4, 4, 32⟩,
  ⟨219, 129, 4, 6, 50⟩,
  ⟨219, 130, 4, 4, 50⟩,
  ⟨219, 136, 4, 4, 50⟩,
  ⟨219, 137, 4, 6, 62⟩,
  ⟨219, 138, 4, 6, 62⟩,
  ⟨219, 144, 4, 6, 50⟩,
  ⟨219, 146, 4, 6, 62⟩,
  ⟨219, 192, 4, 6, 50⟩,
  ⟨219, 193, 2, 8, 60⟩,
  ⟨219, 194, 3, 7, 61⟩,
  ⟨219, 200, 3, 7, 61⟩,
  ⟨219, 201, 2, 8, 64⟩,
  ⟨219, 202, 2, 8, 66⟩,
  ⟨219, 208, 2, 8, 60⟩,
  ⟨219, 210, 2, 8, 64⟩]

theorem erdos1011PriceS8L5Range217Keys : erdos1011PriceS8L5Range217Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range217Domain 217 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range217Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range217Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range217 {R J : Nat}
    (hR : 217 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range217Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range217Keys erdos1011PriceS8L5Range217Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range217
