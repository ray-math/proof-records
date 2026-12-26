import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range123Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range123Table : List Erdos1011PriceWitness := [
  ⟨123, 1, 4, 4, 32⟩,
  ⟨123, 2, 4, 2, 32⟩,
  ⟨123, 8, 4, 2, 32⟩,
  ⟨123, 9, 4, 4, 50⟩,
  ⟨123, 10, 4, 4, 50⟩,
  ⟨123, 16, 4, 4, 32⟩,
  ⟨123, 18, 4, 4, 50⟩,
  ⟨123, 32, 4, 4, 32⟩,
  ⟨123, 33, 4, 6, 50⟩,
  ⟨123, 34, 4, 4, 50⟩,
  ⟨123, 40, 4, 4, 50⟩,
  ⟨123, 41, 4, 6, 62⟩,
  ⟨123, 42, 4, 6, 62⟩,
  ⟨123, 48, 4, 6, 50⟩,
  ⟨123, 50, 4, 6, 62⟩,
  ⟨123, 64, 4, 4, 32⟩,
  ⟨123, 65, 4, 6, 50⟩,
  ⟨123, 66, 4, 4, 50⟩,
  ⟨123, 72, 4, 4, 50⟩,
  ⟨123, 73, 4, 6, 62⟩,
  ⟨123, 74, 4, 6, 62⟩,
  ⟨123, 80, 4, 6, 50⟩,
  ⟨123, 82, 4, 6, 62⟩,
  ⟨123, 96, 4, 6, 50⟩,
  ⟨123, 97, 2, 8, 60⟩,
  ⟨123, 98, 3, 7, 61⟩,
  ⟨123, 104, 3, 7, 61⟩,
  ⟨123, 105, 2, 8, 64⟩,
  ⟨123, 106, 2, 8, 66⟩,
  ⟨123, 112, 2, 8, 60⟩,
  ⟨123, 114, 2, 8, 64⟩,
  ⟨124, 4, 6, 4, 30⟩,
  ⟨124, 8, 6, 6, 30⟩,
  ⟨124, 16, 6, 4, 30⟩,
  ⟨124, 20, 4, 6, 48⟩,
  ⟨124, 32, 6, 6, 30⟩,
  ⟨124, 36, 4, 6, 48⟩,
  ⟨124, 40, 4, 6, 48⟩,
  ⟨124, 48, 4, 6, 48⟩,
  ⟨124, 52, 4, 6, 56⟩,
  ⟨124, 64, 6, 6, 30⟩,
  ⟨124, 68, 4, 6, 48⟩,
  ⟨124, 72, 4, 6, 48⟩,
  ⟨124, 80, 4, 6, 48⟩,
  ⟨124, 84, 4, 6, 56⟩,
  ⟨124, 96, 4, 6, 48⟩,
  ⟨124, 100, 4, 8, 56⟩,
  ⟨124, 104, 3, 8, 56⟩,
  ⟨124, 112, 4, 8, 56⟩,
  ⟨124, 116, 4, 8, 58⟩]

theorem erdos1011PriceS8L5Range123Keys : erdos1011PriceS8L5Range123Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range123Domain 123 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range123Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range123Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range123 {R J : Nat}
    (hR : 123 ≤ R ∧ R < 125) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range123Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range123Keys erdos1011PriceS8L5Range123Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range123
