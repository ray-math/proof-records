import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range32Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range32Table : List Erdos1011PriceWitness := [
  ⟨32, 32, 0, 10, 10⟩,
  ⟨33, 1, 10, 10, 20⟩,
  ⟨33, 32, 10, 10, 20⟩,
  ⟨33, 33, 0, 10, 20⟩,
  ⟨34, 2, 10, 10, 20⟩,
  ⟨34, 32, 10, 10, 20⟩,
  ⟨34, 34, 0, 10, 20⟩,
  ⟨35, 1, 10, 10, 30⟩,
  ⟨35, 2, 10, 10, 30⟩,
  ⟨35, 32, 10, 10, 30⟩,
  ⟨35, 33, 10, 10, 40⟩,
  ⟨35, 34, 10, 10, 40⟩,
  ⟨36, 4, 10, 10, 20⟩,
  ⟨36, 32, 10, 10, 20⟩,
  ⟨36, 36, 0, 10, 20⟩,
  ⟨37, 1, 10, 10, 30⟩,
  ⟨37, 4, 10, 10, 30⟩,
  ⟨37, 5, 10, 10, 40⟩,
  ⟨37, 32, 10, 10, 30⟩,
  ⟨37, 33, 10, 10, 40⟩,
  ⟨37, 36, 10, 10, 40⟩,
  ⟨37, 37, 0, 10, 30⟩,
  ⟨38, 2, 10, 10, 30⟩,
  ⟨38, 4, 10, 10, 30⟩,
  ⟨38, 32, 10, 10, 30⟩,
  ⟨38, 34, 10, 10, 40⟩,
  ⟨38, 36, 10, 10, 40⟩,
  ⟨39, 1, 10, 10, 40⟩,
  ⟨39, 2, 10, 10, 40⟩,
  ⟨39, 4, 10, 10, 40⟩,
  ⟨39, 5, 10, 10, 60⟩,
  ⟨39, 32, 10, 10, 40⟩,
  ⟨39, 33, 10, 10, 60⟩,
  ⟨39, 34, 10, 10, 60⟩,
  ⟨39, 36, 10, 10, 60⟩,
  ⟨39, 37, 10, 10, 60⟩,
  ⟨40, 8, 10, 10, 20⟩,
  ⟨40, 32, 10, 10, 20⟩,
  ⟨40, 40, 0, 10, 20⟩,
  ⟨41, 1, 10, 10, 30⟩,
  ⟨41, 8, 10, 10, 30⟩,
  ⟨41, 9, 10, 10, 40⟩,
  ⟨41, 32, 10, 10, 30⟩,
  ⟨41, 33, 10, 10, 40⟩,
  ⟨41, 40, 10, 10, 40⟩,
  ⟨41, 41, 0, 10, 30⟩,
  ⟨42, 2, 10, 10, 30⟩,
  ⟨42, 8, 10, 10, 30⟩,
  ⟨42, 10, 10, 10, 40⟩,
  ⟨42, 32, 10, 10, 30⟩,
  ⟨42, 34, 10, 10, 40⟩,
  ⟨42, 40, 10, 10, 40⟩,
  ⟨42, 42, 0, 10, 30⟩,
  ⟨43, 1, 10, 10, 40⟩,
  ⟨43, 2, 10, 10, 40⟩,
  ⟨43, 8, 10, 8, 40⟩,
  ⟨43, 9, 10, 10, 60⟩,
  ⟨43, 10, 10, 10, 60⟩,
  ⟨43, 32, 10, 10, 40⟩,
  ⟨43, 33, 10, 10, 60⟩,
  ⟨43, 34, 10, 10, 60⟩,
  ⟨43, 40, 10, 10, 60⟩,
  ⟨43, 41, 10, 10, 60⟩,
  ⟨43, 42, 10, 10, 60⟩,
  ⟨44, 4, 10, 10, 30⟩,
  ⟨44, 8, 10, 10, 30⟩,
  ⟨44, 32, 10, 10, 30⟩,
  ⟨44, 36, 10, 10, 40⟩,
  ⟨44, 40, 10, 10, 40⟩,
  ⟨45, 1, 10, 8, 40⟩,
  ⟨45, 4, 10, 10, 40⟩,
  ⟨45, 5, 10, 10, 60⟩,
  ⟨45, 8, 10, 10, 40⟩,
  ⟨45, 9, 10, 10, 60⟩,
  ⟨45, 32, 10, 10, 40⟩,
  ⟨45, 33, 10, 10, 60⟩,
  ⟨45, 36, 10, 10, 60⟩,
  ⟨45, 37, 10, 10, 60⟩,
  ⟨45, 40, 10, 10, 60⟩,
  ⟨45, 41, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range32Keys : erdos1011PriceS10A5L5Range32Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range32Domain 32 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range32Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range32Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range32 {R J : Nat}
    (hR : 32 ≤ R ∧ R < 46) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range32Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range32Keys erdos1011PriceS10A5L5Range32Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range32
