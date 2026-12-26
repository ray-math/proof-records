import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range210Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 8, 4, 30⟩,
  ⟨210, 16, 8, 4, 30⟩,
  ⟨210, 18, 6, 6, 44⟩,
  ⟨210, 64, 6, 8, 30⟩,
  ⟨210, 66, 6, 8, 44⟩,
  ⟨210, 80, 6, 8, 44⟩,
  ⟨210, 82, 6, 8, 46⟩,
  ⟨210, 128, 6, 8, 30⟩,
  ⟨210, 130, 6, 8, 44⟩,
  ⟨210, 144, 6, 8, 44⟩,
  ⟨210, 146, 6, 8, 46⟩,
  ⟨210, 192, 4, 8, 40⟩,
  ⟨210, 194, 2, 8, 44⟩,
  ⟨210, 208, 2, 8, 44⟩,
  ⟨210, 210, 0, 10, 40⟩,
  ⟨211, 1, 6, 6, 30⟩,
  ⟨211, 2, 6, 4, 30⟩,
  ⟨211, 16, 6, 4, 30⟩,
  ⟨211, 18, 4, 6, 48⟩,
  ⟨211, 64, 6, 6, 30⟩,
  ⟨211, 65, 4, 6, 48⟩,
  ⟨211, 66, 4, 6, 48⟩,
  ⟨211, 80, 4, 6, 48⟩,
  ⟨211, 82, 4, 6, 56⟩,
  ⟨211, 128, 6, 6, 30⟩,
  ⟨211, 129, 4, 6, 48⟩,
  ⟨211, 130, 4, 6, 48⟩,
  ⟨211, 144, 4, 6, 48⟩,
  ⟨211, 146, 4, 6, 56⟩,
  ⟨211, 192, 4, 6, 48⟩,
  ⟨211, 193, 3, 8, 56⟩,
  ⟨211, 194, 4, 8, 56⟩,
  ⟨211, 208, 4, 8, 56⟩,
  ⟨211, 210, 4, 8, 58⟩,
  ⟨212, 4, 8, 4, 30⟩,
  ⟨212, 16, 8, 4, 30⟩,
  ⟨212, 20, 6, 6, 44⟩,
  ⟨212, 64, 6, 8, 30⟩,
  ⟨212, 68, 6, 8, 44⟩,
  ⟨212, 80, 6, 8, 44⟩,
  ⟨212, 84, 6, 8, 46⟩,
  ⟨212, 128, 6, 8, 30⟩,
  ⟨212, 132, 6, 8, 44⟩,
  ⟨212, 144, 6, 8, 44⟩,
  ⟨212, 148, 6, 8, 46⟩,
  ⟨212, 192, 4, 8, 40⟩,
  ⟨212, 196, 2, 8, 44⟩,
  ⟨212, 208, 2, 8, 44⟩,
  ⟨212, 212, 0, 10, 40⟩,
  ⟨213, 1, 6, 4, 34⟩,
  ⟨213, 4, 6, 2, 32⟩,
  ⟨213, 5, 6, 4, 52⟩,
  ⟨213, 16, 6, 4, 34⟩,
  ⟨213, 20, 6, 4, 52⟩,
  ⟨213, 64, 6, 6, 34⟩,
  ⟨213, 65, 4, 6, 52⟩,
  ⟨213, 68, 4, 6, 52⟩,
  ⟨213, 69, 4, 6, 60⟩,
  ⟨213, 80, 4, 6, 52⟩,
  ⟨213, 84, 4, 6, 60⟩,
  ⟨213, 128, 6, 6, 34⟩,
  ⟨213, 129, 4, 6, 52⟩,
  ⟨213, 132, 4, 6, 52⟩,
  ⟨213, 133, 4, 6, 60⟩,
  ⟨213, 144, 4, 6, 52⟩,
  ⟨213, 148, 4, 6, 60⟩,
  ⟨213, 192, 4, 8, 46⟩,
  ⟨213, 193, 2, 8, 52⟩,
  ⟨213, 196, 2, 8, 54⟩,
  ⟨213, 197, 2, 8, 54⟩,
  ⟨213, 208, 2, 8, 52⟩,
  ⟨213, 212, 2, 8, 54⟩]

theorem erdos1011PriceS8L5Range210Keys : erdos1011PriceS8L5Range210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range210Domain 210 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range210Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range210Keys erdos1011PriceS8L5Range210Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range210
