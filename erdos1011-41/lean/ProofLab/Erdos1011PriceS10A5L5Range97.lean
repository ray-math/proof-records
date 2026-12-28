import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range97Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range97Table : List Erdos1011PriceWitness := [
  ⟨97, 1, 10, 10, 30⟩,
  ⟨97, 32, 10, 10, 30⟩,
  ⟨97, 33, 10, 10, 40⟩,
  ⟨97, 64, 10, 10, 30⟩,
  ⟨97, 65, 10, 10, 40⟩,
  ⟨97, 96, 8, 10, 40⟩,
  ⟨97, 97, 0, 10, 30⟩,
  ⟨98, 2, 10, 10, 30⟩,
  ⟨98, 32, 10, 10, 30⟩,
  ⟨98, 34, 10, 10, 40⟩,
  ⟨98, 64, 10, 10, 30⟩,
  ⟨98, 66, 10, 10, 40⟩,
  ⟨98, 96, 8, 10, 40⟩,
  ⟨98, 98, 0, 10, 30⟩,
  ⟨99, 1, 10, 10, 40⟩,
  ⟨99, 2, 10, 10, 40⟩,
  ⟨99, 32, 10, 10, 40⟩,
  ⟨99, 33, 10, 10, 60⟩,
  ⟨99, 34, 10, 10, 60⟩,
  ⟨99, 64, 10, 10, 40⟩,
  ⟨99, 65, 10, 10, 60⟩,
  ⟨99, 66, 10, 10, 60⟩,
  ⟨99, 96, 8, 10, 60⟩,
  ⟨99, 97, 8, 10, 58⟩,
  ⟨99, 98, 8, 10, 58⟩,
  ⟨100, 4, 10, 10, 30⟩,
  ⟨100, 32, 10, 10, 30⟩,
  ⟨100, 36, 10, 10, 40⟩,
  ⟨100, 64, 10, 10, 30⟩,
  ⟨100, 68, 10, 10, 40⟩,
  ⟨100, 96, 8, 10, 40⟩,
  ⟨100, 100, 0, 10, 30⟩,
  ⟨101, 1, 10, 8, 40⟩,
  ⟨101, 4, 10, 8, 40⟩,
  ⟨101, 5, 10, 10, 60⟩,
  ⟨101, 32, 10, 10, 40⟩,
  ⟨101, 33, 10, 10, 60⟩,
  ⟨101, 36, 10, 10, 60⟩,
  ⟨101, 37, 10, 10, 60⟩,
  ⟨101, 64, 10, 10, 40⟩,
  ⟨101, 65, 10, 10, 60⟩,
  ⟨101, 68, 10, 10, 60⟩,
  ⟨101, 69, 10, 10, 60⟩,
  ⟨101, 96, 8, 10, 56⟩,
  ⟨101, 97, 8, 10, 56⟩,
  ⟨101, 100, 8, 10, 56⟩,
  ⟨101, 101, 0, 10, 40⟩,
  ⟨102, 2, 10, 10, 40⟩,
  ⟨102, 4, 10, 10, 40⟩,
  ⟨102, 32, 10, 10, 40⟩,
  ⟨102, 34, 10, 10, 60⟩,
  ⟨102, 36, 10, 10, 60⟩,
  ⟨102, 64, 10, 10, 40⟩,
  ⟨102, 66, 10, 10, 60⟩,
  ⟨102, 68, 10, 10, 60⟩,
  ⟨102, 96, 8, 10, 60⟩,
  ⟨102, 98, 8, 10, 58⟩,
  ⟨102, 100, 8, 10, 58⟩,
  ⟨103, 1, 10, 8, 50⟩,
  ⟨103, 2, 10, 10, 50⟩,
  ⟨103, 4, 10, 8, 50⟩,
  ⟨103, 5, 8, 10, 80⟩,
  ⟨103, 32, 10, 10, 50⟩,
  ⟨103, 33, 8, 10, 78⟩,
  ⟨103, 34, 8, 10, 76⟩,
  ⟨103, 36, 8, 10, 78⟩,
  ⟨103, 37, 8, 10, 86⟩,
  ⟨103, 64, 10, 10, 50⟩,
  ⟨103, 65, 8, 10, 78⟩,
  ⟨103, 66, 8, 10, 76⟩,
  ⟨103, 68, 8, 10, 78⟩,
  ⟨103, 69, 8, 10, 86⟩,
  ⟨103, 96, 8, 10, 76⟩,
  ⟨103, 97, 8, 10, 84⟩,
  ⟨103, 98, 8, 10, 82⟩,
  ⟨103, 100, 8, 10, 84⟩,
  ⟨103, 101, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range97Keys : erdos1011PriceS10A5L5Range97Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range97Domain 97 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range97Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range97Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range97 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 104) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range97Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range97Keys erdos1011PriceS10A5L5Range97Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range97
