import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range210Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 10, 8, 40⟩,
  ⟨210, 16, 10, 8, 40⟩,
  ⟨210, 18, 10, 10, 60⟩,
  ⟨210, 64, 10, 10, 40⟩,
  ⟨210, 66, 10, 10, 60⟩,
  ⟨210, 80, 10, 10, 60⟩,
  ⟨210, 82, 10, 10, 60⟩,
  ⟨210, 128, 10, 10, 40⟩,
  ⟨210, 130, 10, 10, 60⟩,
  ⟨210, 144, 10, 10, 60⟩,
  ⟨210, 146, 10, 10, 60⟩,
  ⟨210, 192, 8, 10, 56⟩,
  ⟨210, 194, 8, 10, 56⟩,
  ⟨210, 208, 8, 10, 56⟩,
  ⟨210, 210, 0, 10, 40⟩,
  ⟨211, 1, 10, 10, 50⟩,
  ⟨211, 2, 10, 8, 50⟩,
  ⟨211, 16, 10, 8, 50⟩,
  ⟨211, 18, 8, 10, 80⟩,
  ⟨211, 64, 10, 10, 50⟩,
  ⟨211, 65, 8, 10, 76⟩,
  ⟨211, 66, 8, 10, 78⟩,
  ⟨211, 80, 8, 10, 78⟩,
  ⟨211, 82, 8, 10, 86⟩,
  ⟨211, 128, 10, 10, 50⟩,
  ⟨211, 129, 8, 10, 76⟩,
  ⟨211, 130, 8, 10, 78⟩,
  ⟨211, 144, 8, 10, 78⟩,
  ⟨211, 146, 8, 10, 86⟩,
  ⟨211, 192, 8, 10, 76⟩,
  ⟨211, 193, 8, 10, 82⟩,
  ⟨211, 194, 8, 10, 84⟩,
  ⟨211, 208, 8, 10, 84⟩,
  ⟨211, 210, 8, 10, 76⟩,
  ⟨212, 4, 10, 8, 40⟩,
  ⟨212, 16, 10, 8, 40⟩,
  ⟨212, 20, 10, 10, 60⟩,
  ⟨212, 64, 10, 10, 40⟩,
  ⟨212, 68, 10, 10, 60⟩,
  ⟨212, 80, 10, 10, 60⟩,
  ⟨212, 84, 10, 10, 60⟩,
  ⟨212, 128, 10, 10, 40⟩,
  ⟨212, 132, 10, 10, 60⟩,
  ⟨212, 144, 10, 10, 60⟩,
  ⟨212, 148, 10, 10, 60⟩,
  ⟨212, 192, 8, 10, 56⟩,
  ⟨212, 196, 8, 10, 56⟩,
  ⟨212, 208, 8, 10, 56⟩,
  ⟨212, 212, 0, 10, 40⟩,
  ⟨213, 1, 10, 8, 50⟩,
  ⟨213, 4, 10, 6, 48⟩,
  ⟨213, 5, 10, 8, 80⟩,
  ⟨213, 16, 10, 8, 50⟩,
  ⟨213, 20, 10, 8, 80⟩,
  ⟨213, 64, 10, 10, 50⟩,
  ⟨213, 65, 8, 10, 80⟩,
  ⟨213, 68, 10, 10, 80⟩,
  ⟨213, 69, 8, 10, 90⟩,
  ⟨213, 80, 8, 10, 80⟩,
  ⟨213, 84, 8, 10, 90⟩,
  ⟨213, 128, 10, 10, 50⟩,
  ⟨213, 129, 8, 10, 80⟩,
  ⟨213, 132, 10, 10, 80⟩,
  ⟨213, 133, 8, 10, 90⟩,
  ⟨213, 144, 8, 10, 80⟩,
  ⟨213, 148, 8, 10, 90⟩,
  ⟨213, 192, 8, 10, 72⟩,
  ⟨213, 193, 6, 10, 80⟩,
  ⟨213, 196, 8, 10, 82⟩,
  ⟨213, 197, 8, 10, 74⟩,
  ⟨213, 208, 6, 10, 80⟩,
  ⟨213, 212, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range210Keys : erdos1011PriceS10A5L5Range210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range210Domain 210 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range210Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range210Keys erdos1011PriceS10A5L5Range210Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range210
