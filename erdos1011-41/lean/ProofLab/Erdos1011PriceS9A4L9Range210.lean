import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range210Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range210Table : List Erdos1011PriceWitness := [
  ⟨210, 2, 6, 6, 30⟩,
  ⟨210, 16, 6, 6, 30⟩,
  ⟨210, 18, 6, 6, 42⟩,
  ⟨210, 64, 6, 6, 30⟩,
  ⟨210, 66, 6, 6, 44⟩,
  ⟨210, 80, 6, 6, 46⟩,
  ⟨210, 82, 6, 8, 46⟩,
  ⟨210, 128, 6, 8, 28⟩,
  ⟨210, 130, 6, 8, 40⟩,
  ⟨210, 144, 6, 8, 42⟩,
  ⟨210, 146, 6, 8, 42⟩,
  ⟨211, 1, 6, 6, 32⟩,
  ⟨211, 2, 6, 6, 32⟩,
  ⟨211, 16, 6, 4, 32⟩,
  ⟨211, 17, 6, 6, 50⟩,
  ⟨211, 18, 4, 6, 50⟩,
  ⟨211, 64, 6, 6, 32⟩,
  ⟨211, 65, 6, 6, 50⟩,
  ⟨211, 66, 4, 6, 50⟩,
  ⟨211, 80, 6, 6, 52⟩,
  ⟨211, 81, 4, 6, 60⟩,
  ⟨211, 82, 4, 8, 56⟩,
  ⟨211, 128, 6, 6, 32⟩,
  ⟨211, 129, 6, 6, 54⟩,
  ⟨211, 130, 4, 6, 50⟩,
  ⟨211, 144, 6, 6, 50⟩,
  ⟨211, 145, 4, 6, 62⟩,
  ⟨211, 146, 4, 6, 54⟩,
  ⟨212, 4, 6, 6, 30⟩,
  ⟨212, 16, 6, 4, 30⟩,
  ⟨212, 20, 6, 6, 42⟩,
  ⟨212, 64, 6, 6, 30⟩,
  ⟨212, 68, 6, 6, 42⟩,
  ⟨212, 80, 6, 6, 44⟩,
  ⟨212, 84, 6, 8, 46⟩,
  ⟨212, 128, 6, 8, 28⟩,
  ⟨212, 132, 6, 8, 42⟩,
  ⟨212, 144, 6, 6, 42⟩,
  ⟨212, 148, 6, 8, 44⟩,
  ⟨213, 1, 6, 4, 34⟩,
  ⟨213, 4, 6, 4, 34⟩,
  ⟨213, 5, 6, 6, 52⟩,
  ⟨213, 16, 6, 4, 34⟩,
  ⟨213, 17, 6, 4, 52⟩,
  ⟨213, 20, 6, 6, 52⟩,
  ⟨213, 21, 6, 6, 58⟩,
  ⟨213, 64, 6, 6, 34⟩,
  ⟨213, 65, 4, 6, 52⟩,
  ⟨213, 68, 4, 6, 52⟩,
  ⟨213, 69, 4, 6, 56⟩,
  ⟨213, 80, 4, 6, 54⟩,
  ⟨213, 81, 4, 6, 58⟩,
  ⟨213, 84, 4, 6, 60⟩,
  ⟨213, 85, 4, 6, 58⟩,
  ⟨213, 128, 6, 6, 34⟩,
  ⟨213, 129, 4, 6, 54⟩,
  ⟨213, 132, 4, 6, 52⟩,
  ⟨213, 133, 4, 6, 60⟩,
  ⟨213, 144, 4, 6, 52⟩,
  ⟨213, 145, 4, 6, 58⟩,
  ⟨213, 148, 4, 6, 56⟩,
  ⟨213, 149, 4, 6, 58⟩,
  ⟨214, 2, 6, 6, 34⟩,
  ⟨214, 4, 6, 6, 34⟩,
  ⟨214, 16, 6, 4, 32⟩,
  ⟨214, 18, 6, 6, 52⟩,
  ⟨214, 20, 6, 6, 52⟩,
  ⟨214, 64, 6, 6, 34⟩,
  ⟨214, 66, 4, 6, 54⟩,
  ⟨214, 68, 6, 6, 52⟩,
  ⟨214, 80, 6, 6, 52⟩,
  ⟨214, 82, 4, 6, 62⟩,
  ⟨214, 84, 6, 6, 62⟩,
  ⟨214, 128, 6, 6, 34⟩,
  ⟨214, 130, 4, 8, 48⟩,
  ⟨214, 132, 4, 6, 54⟩,
  ⟨214, 144, 6, 6, 52⟩,
  ⟨214, 146, 4, 6, 56⟩,
  ⟨214, 148, 4, 6, 62⟩]

theorem erdos1011PriceS9A4L9Range210Keys : erdos1011PriceS9A4L9Range210Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range210Domain 210 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range210Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range210Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range210 {R J : Nat}
    (hR : 210 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range210Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range210Keys erdos1011PriceS9A4L9Range210Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range210
