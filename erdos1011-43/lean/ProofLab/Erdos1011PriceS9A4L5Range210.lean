import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range210Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 8, 6, 32⟩,
  ⟨210, 16, 8, 6, 32⟩,
  ⟨210, 18, 8, 8, 48⟩,
  ⟨210, 64, 8, 8, 32⟩,
  ⟨210, 66, 8, 8, 48⟩,
  ⟨210, 80, 8, 8, 48⟩,
  ⟨210, 82, 8, 8, 48⟩,
  ⟨210, 128, 8, 8, 32⟩,
  ⟨210, 130, 8, 8, 48⟩,
  ⟨210, 144, 8, 8, 48⟩,
  ⟨210, 146, 8, 8, 48⟩,
  ⟨210, 192, 6, 8, 44⟩,
  ⟨210, 194, 6, 8, 44⟩,
  ⟨210, 208, 6, 8, 44⟩,
  ⟨210, 210, 0, 8, 32⟩,
  ⟨211, 1, 8, 8, 40⟩,
  ⟨211, 2, 8, 6, 40⟩,
  ⟨211, 16, 8, 6, 40⟩,
  ⟨211, 18, 6, 8, 64⟩,
  ⟨211, 64, 8, 8, 40⟩,
  ⟨211, 65, 6, 8, 60⟩,
  ⟨211, 66, 6, 8, 62⟩,
  ⟨211, 80, 6, 8, 62⟩,
  ⟨211, 82, 6, 8, 68⟩,
  ⟨211, 128, 8, 8, 40⟩,
  ⟨211, 129, 6, 8, 60⟩,
  ⟨211, 130, 6, 8, 62⟩,
  ⟨211, 144, 6, 8, 62⟩,
  ⟨211, 146, 6, 8, 68⟩,
  ⟨211, 192, 6, 8, 60⟩,
  ⟨211, 193, 6, 8, 64⟩,
  ⟨211, 194, 6, 8, 66⟩,
  ⟨211, 208, 6, 8, 66⟩,
  ⟨211, 210, 6, 8, 60⟩,
  ⟨212, 4, 8, 6, 32⟩,
  ⟨212, 16, 8, 6, 32⟩,
  ⟨212, 20, 8, 8, 48⟩,
  ⟨212, 64, 8, 8, 32⟩,
  ⟨212, 68, 8, 8, 48⟩,
  ⟨212, 80, 8, 8, 48⟩,
  ⟨212, 84, 8, 8, 48⟩,
  ⟨212, 128, 8, 8, 32⟩,
  ⟨212, 132, 8, 8, 48⟩,
  ⟨212, 144, 8, 8, 48⟩,
  ⟨212, 148, 8, 8, 48⟩,
  ⟨212, 192, 6, 8, 44⟩,
  ⟨212, 196, 6, 8, 44⟩,
  ⟨212, 208, 6, 8, 44⟩,
  ⟨212, 212, 0, 8, 32⟩,
  ⟨213, 1, 8, 6, 40⟩,
  ⟨213, 4, 8, 4, 38⟩,
  ⟨213, 5, 8, 6, 64⟩,
  ⟨213, 16, 8, 6, 40⟩,
  ⟨213, 20, 8, 6, 64⟩,
  ⟨213, 64, 8, 8, 40⟩,
  ⟨213, 65, 6, 8, 62⟩,
  ⟨213, 68, 6, 8, 64⟩,
  ⟨213, 69, 6, 8, 70⟩,
  ⟨213, 80, 6, 8, 62⟩,
  ⟨213, 84, 6, 8, 70⟩,
  ⟨213, 128, 8, 8, 40⟩,
  ⟨213, 129, 6, 8, 62⟩,
  ⟨213, 132, 6, 8, 64⟩,
  ⟨213, 133, 6, 8, 70⟩,
  ⟨213, 144, 6, 8, 62⟩,
  ⟨213, 148, 6, 8, 70⟩,
  ⟨213, 192, 6, 8, 56⟩,
  ⟨213, 193, 4, 8, 60⟩,
  ⟨213, 196, 6, 8, 64⟩,
  ⟨213, 197, 4, 8, 58⟩,
  ⟨213, 208, 4, 8, 60⟩,
  ⟨213, 212, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L5Range210Keys : erdos1011PriceS9A4L5Range210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range210Domain 210 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range210Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range210Keys erdos1011PriceS9A4L5Range210Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range210
