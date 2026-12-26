import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range97Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range97Table : List Erdos1011PriceWitness := [
  ⟨97, 1, 8, 6, 22⟩,
  ⟨97, 32, 8, 8, 24⟩,
  ⟨97, 33, 8, 8, 32⟩,
  ⟨97, 64, 8, 8, 24⟩,
  ⟨97, 65, 8, 8, 32⟩,
  ⟨97, 96, 4, 10, 32⟩,
  ⟨97, 97, 0, 10, 30⟩,
  ⟨98, 2, 8, 6, 22⟩,
  ⟨98, 32, 8, 8, 24⟩,
  ⟨98, 34, 8, 8, 32⟩,
  ⟨98, 64, 8, 8, 24⟩,
  ⟨98, 66, 8, 8, 32⟩,
  ⟨98, 96, 4, 10, 32⟩,
  ⟨98, 98, 0, 10, 30⟩,
  ⟨99, 1, 6, 6, 28⟩,
  ⟨99, 2, 6, 6, 28⟩,
  ⟨99, 32, 6, 6, 28⟩,
  ⟨99, 33, 6, 8, 42⟩,
  ⟨99, 34, 6, 8, 42⟩,
  ⟨99, 64, 6, 6, 28⟩,
  ⟨99, 65, 6, 8, 42⟩,
  ⟨99, 66, 6, 8, 42⟩,
  ⟨99, 96, 4, 8, 42⟩,
  ⟨99, 97, 4, 8, 46⟩,
  ⟨99, 98, 4, 8, 46⟩,
  ⟨100, 4, 8, 6, 22⟩,
  ⟨100, 32, 8, 8, 24⟩,
  ⟨100, 36, 8, 8, 32⟩,
  ⟨100, 64, 8, 8, 24⟩,
  ⟨100, 68, 8, 8, 32⟩,
  ⟨100, 96, 4, 10, 32⟩,
  ⟨100, 100, 0, 10, 30⟩,
  ⟨101, 1, 8, 4, 30⟩,
  ⟨101, 4, 8, 4, 30⟩,
  ⟨101, 5, 6, 6, 44⟩,
  ⟨101, 32, 6, 8, 30⟩,
  ⟨101, 33, 6, 8, 44⟩,
  ⟨101, 36, 6, 8, 44⟩,
  ⟨101, 37, 6, 8, 46⟩,
  ⟨101, 64, 6, 8, 30⟩,
  ⟨101, 65, 6, 8, 44⟩,
  ⟨101, 68, 6, 8, 44⟩,
  ⟨101, 69, 6, 8, 46⟩,
  ⟨101, 96, 4, 8, 40⟩,
  ⟨101, 97, 2, 8, 44⟩,
  ⟨101, 100, 2, 8, 44⟩,
  ⟨101, 101, 0, 10, 40⟩,
  ⟨102, 2, 6, 6, 28⟩,
  ⟨102, 4, 6, 6, 28⟩,
  ⟨102, 32, 6, 6, 28⟩,
  ⟨102, 34, 6, 8, 42⟩,
  ⟨102, 36, 6, 8, 42⟩,
  ⟨102, 64, 6, 6, 28⟩,
  ⟨102, 66, 6, 8, 42⟩,
  ⟨102, 68, 6, 8, 42⟩,
  ⟨102, 96, 4, 8, 42⟩,
  ⟨102, 98, 4, 8, 46⟩,
  ⟨102, 100, 4, 8, 46⟩,
  ⟨103, 1, 6, 4, 30⟩,
  ⟨103, 2, 6, 6, 30⟩,
  ⟨103, 4, 6, 4, 30⟩,
  ⟨103, 5, 4, 6, 48⟩,
  ⟨103, 32, 6, 6, 30⟩,
  ⟨103, 33, 4, 6, 48⟩,
  ⟨103, 34, 4, 6, 48⟩,
  ⟨103, 36, 4, 6, 48⟩,
  ⟨103, 37, 4, 6, 56⟩,
  ⟨103, 64, 6, 6, 30⟩,
  ⟨103, 65, 4, 6, 48⟩,
  ⟨103, 66, 4, 6, 48⟩,
  ⟨103, 68, 4, 6, 48⟩,
  ⟨103, 69, 4, 6, 56⟩,
  ⟨103, 96, 4, 6, 48⟩,
  ⟨103, 97, 4, 8, 56⟩,
  ⟨103, 98, 3, 8, 56⟩,
  ⟨103, 100, 4, 8, 56⟩,
  ⟨103, 101, 4, 8, 58⟩]

theorem erdos1011PriceS8L5Range97Keys : erdos1011PriceS8L5Range97Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range97Domain 97 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range97Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range97Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range97 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 104) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range97Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range97Keys erdos1011PriceS8L5Range97Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range97
