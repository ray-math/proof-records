import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range109Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 6, 2, 32⟩,
  ⟨109, 4, 6, 4, 34⟩,
  ⟨109, 5, 6, 4, 52⟩,
  ⟨109, 8, 6, 4, 34⟩,
  ⟨109, 9, 6, 4, 52⟩,
  ⟨109, 32, 6, 6, 34⟩,
  ⟨109, 33, 4, 6, 52⟩,
  ⟨109, 36, 4, 6, 52⟩,
  ⟨109, 37, 4, 6, 60⟩,
  ⟨109, 40, 4, 6, 52⟩,
  ⟨109, 41, 4, 6, 60⟩,
  ⟨109, 64, 6, 6, 34⟩,
  ⟨109, 65, 4, 6, 52⟩,
  ⟨109, 68, 4, 6, 52⟩,
  ⟨109, 69, 4, 6, 60⟩,
  ⟨109, 72, 4, 6, 52⟩,
  ⟨109, 73, 4, 6, 60⟩,
  ⟨109, 96, 4, 8, 46⟩,
  ⟨109, 97, 2, 8, 54⟩,
  ⟨109, 100, 2, 8, 52⟩,
  ⟨109, 101, 2, 8, 54⟩,
  ⟨109, 104, 2, 8, 52⟩,
  ⟨109, 105, 2, 8, 54⟩,
  ⟨110, 2, 6, 4, 30⟩,
  ⟨110, 4, 6, 6, 30⟩,
  ⟨110, 8, 6, 4, 30⟩,
  ⟨110, 10, 4, 6, 48⟩,
  ⟨110, 32, 6, 6, 30⟩,
  ⟨110, 34, 4, 6, 48⟩,
  ⟨110, 36, 4, 6, 48⟩,
  ⟨110, 40, 4, 6, 48⟩,
  ⟨110, 42, 4, 6, 56⟩,
  ⟨110, 64, 6, 6, 30⟩,
  ⟨110, 66, 4, 6, 48⟩,
  ⟨110, 68, 4, 6, 48⟩,
  ⟨110, 72, 4, 6, 48⟩,
  ⟨110, 74, 4, 6, 56⟩,
  ⟨110, 96, 4, 6, 48⟩,
  ⟨110, 98, 4, 8, 56⟩,
  ⟨110, 100, 3, 8, 56⟩,
  ⟨110, 104, 4, 8, 56⟩,
  ⟨110, 106, 4, 8, 58⟩,
  ⟨111, 1, 4, 2, 32⟩,
  ⟨111, 2, 4, 4, 32⟩,
  ⟨111, 4, 4, 4, 32⟩,
  ⟨111, 5, 4, 4, 50⟩,
  ⟨111, 8, 4, 2, 32⟩,
  ⟨111, 9, 4, 4, 50⟩,
  ⟨111, 10, 4, 4, 50⟩,
  ⟨111, 32, 4, 4, 32⟩,
  ⟨111, 33, 4, 4, 50⟩,
  ⟨111, 34, 4, 6, 50⟩,
  ⟨111, 36, 4, 6, 50⟩,
  ⟨111, 37, 4, 6, 62⟩,
  ⟨111, 40, 4, 4, 50⟩,
  ⟨111, 41, 4, 6, 62⟩,
  ⟨111, 42, 4, 6, 62⟩,
  ⟨111, 64, 4, 4, 32⟩,
  ⟨111, 65, 4, 4, 50⟩,
  ⟨111, 66, 4, 6, 50⟩,
  ⟨111, 68, 4, 6, 50⟩,
  ⟨111, 69, 4, 6, 62⟩,
  ⟨111, 72, 4, 4, 50⟩,
  ⟨111, 73, 4, 6, 62⟩,
  ⟨111, 74, 4, 6, 62⟩,
  ⟨111, 96, 4, 6, 50⟩,
  ⟨111, 97, 3, 7, 61⟩,
  ⟨111, 98, 2, 8, 60⟩,
  ⟨111, 100, 2, 8, 60⟩,
  ⟨111, 101, 2, 8, 64⟩,
  ⟨111, 104, 3, 7, 61⟩,
  ⟨111, 105, 2, 8, 66⟩,
  ⟨111, 106, 2, 8, 64⟩,
  ⟨112, 16, 8, 6, 22⟩,
  ⟨112, 32, 8, 8, 24⟩,
  ⟨112, 48, 8, 8, 32⟩,
  ⟨112, 64, 8, 8, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨112, 96, 4, 10, 32⟩,
  ⟨112, 112, 0, 10, 30⟩]

theorem erdos1011PriceS8L5Range109Keys : erdos1011PriceS8L5Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range109Domain 109 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range109Keys erdos1011PriceS8L5Range109Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range109
