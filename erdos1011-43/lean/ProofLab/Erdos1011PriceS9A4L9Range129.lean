import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range129Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range129Table : List Erdos1011PriceWitness := [
  ⟨129, 1, 6, 6, 16⟩,
  ⟨129, 128, 6, 6, 16⟩,
  ⟨129, 129, 0, 8, 16⟩,
  ⟨130, 2, 8, 8, 16⟩,
  ⟨130, 128, 8, 8, 16⟩,
  ⟨130, 130, 0, 8, 16⟩,
  ⟨131, 1, 8, 6, 24⟩,
  ⟨131, 2, 6, 8, 22⟩,
  ⟨131, 128, 8, 6, 22⟩,
  ⟨131, 129, 8, 8, 32⟩,
  ⟨131, 130, 6, 8, 30⟩,
  ⟨132, 4, 8, 8, 16⟩,
  ⟨132, 128, 8, 8, 16⟩,
  ⟨132, 132, 0, 8, 16⟩,
  ⟨133, 1, 6, 6, 22⟩,
  ⟨133, 4, 6, 6, 22⟩,
  ⟨133, 5, 6, 6, 30⟩,
  ⟨133, 128, 6, 6, 22⟩,
  ⟨133, 129, 6, 6, 30⟩,
  ⟨133, 132, 6, 6, 28⟩,
  ⟨133, 133, 0, 8, 24⟩,
  ⟨134, 2, 8, 8, 24⟩,
  ⟨134, 4, 8, 8, 24⟩,
  ⟨134, 128, 8, 6, 24⟩,
  ⟨134, 130, 6, 8, 32⟩,
  ⟨134, 132, 8, 8, 32⟩,
  ⟨135, 1, 8, 6, 30⟩,
  ⟨135, 2, 6, 8, 28⟩,
  ⟨135, 4, 6, 6, 32⟩,
  ⟨135, 5, 6, 6, 46⟩,
  ⟨135, 128, 8, 4, 30⟩,
  ⟨135, 129, 6, 6, 46⟩,
  ⟨135, 130, 6, 8, 42⟩,
  ⟨135, 132, 6, 6, 44⟩,
  ⟨135, 133, 6, 8, 48⟩,
  ⟨136, 8, 8, 8, 16⟩,
  ⟨136, 128, 8, 8, 16⟩,
  ⟨136, 136, 0, 8, 16⟩,
  ⟨137, 1, 6, 6, 24⟩,
  ⟨137, 8, 6, 8, 22⟩,
  ⟨137, 9, 6, 8, 28⟩,
  ⟨137, 128, 8, 6, 22⟩,
  ⟨137, 129, 6, 8, 32⟩,
  ⟨137, 136, 6, 8, 30⟩,
  ⟨137, 137, 0, 8, 24⟩,
  ⟨138, 2, 6, 6, 24⟩,
  ⟨138, 8, 8, 6, 22⟩,
  ⟨138, 10, 6, 8, 32⟩,
  ⟨138, 128, 6, 8, 22⟩,
  ⟨138, 130, 6, 8, 28⟩,
  ⟨138, 136, 6, 8, 30⟩,
  ⟨138, 138, 0, 8, 24⟩,
  ⟨139, 1, 6, 6, 28⟩,
  ⟨139, 2, 6, 6, 28⟩,
  ⟨139, 8, 6, 6, 28⟩,
  ⟨139, 9, 6, 6, 40⟩,
  ⟨139, 10, 6, 8, 42⟩,
  ⟨139, 128, 6, 6, 28⟩,
  ⟨139, 129, 6, 8, 42⟩,
  ⟨139, 130, 6, 6, 40⟩,
  ⟨139, 136, 6, 6, 40⟩,
  ⟨139, 137, 6, 8, 44⟩,
  ⟨139, 138, 6, 8, 44⟩,
  ⟨140, 4, 6, 8, 24⟩,
  ⟨140, 8, 6, 8, 24⟩,
  ⟨140, 128, 8, 6, 22⟩,
  ⟨140, 132, 6, 8, 32⟩,
  ⟨140, 136, 6, 8, 32⟩,
  ⟨141, 1, 6, 4, 30⟩,
  ⟨141, 4, 6, 6, 30⟩,
  ⟨141, 5, 6, 6, 44⟩,
  ⟨141, 8, 6, 8, 28⟩,
  ⟨141, 9, 6, 6, 42⟩,
  ⟨141, 128, 6, 6, 30⟩,
  ⟨141, 129, 6, 6, 42⟩,
  ⟨141, 132, 6, 6, 42⟩,
  ⟨141, 133, 6, 8, 46⟩,
  ⟨141, 136, 6, 8, 42⟩,
  ⟨141, 137, 6, 8, 44⟩]

theorem erdos1011PriceS9A4L9Range129Keys : erdos1011PriceS9A4L9Range129Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range129Domain 129 13 := by decide +kernel

theorem erdos1011PriceS9A4L9Range129Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range129Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range129 {R J : Nat}
    (hR : 129 ≤ R ∧ R < 142) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range129Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range129Keys erdos1011PriceS9A4L9Range129Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range129
