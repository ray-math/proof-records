import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range129Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range129Table : List Erdos1011PriceWitness := [
  ⟨129, 1, 8, 8, 16⟩,
  ⟨129, 128, 8, 8, 16⟩,
  ⟨129, 129, 0, 8, 16⟩,
  ⟨130, 2, 8, 8, 16⟩,
  ⟨130, 128, 8, 8, 16⟩,
  ⟨130, 130, 0, 8, 16⟩,
  ⟨131, 1, 8, 8, 24⟩,
  ⟨131, 2, 8, 8, 24⟩,
  ⟨131, 128, 8, 8, 24⟩,
  ⟨131, 129, 8, 8, 32⟩,
  ⟨131, 130, 8, 8, 32⟩,
  ⟨132, 4, 8, 8, 16⟩,
  ⟨132, 128, 8, 8, 16⟩,
  ⟨132, 132, 0, 8, 16⟩,
  ⟨133, 1, 8, 8, 24⟩,
  ⟨133, 4, 8, 8, 24⟩,
  ⟨133, 5, 8, 8, 32⟩,
  ⟨133, 128, 8, 8, 24⟩,
  ⟨133, 129, 8, 8, 32⟩,
  ⟨133, 132, 8, 8, 32⟩,
  ⟨133, 133, 0, 8, 24⟩,
  ⟨134, 2, 8, 8, 24⟩,
  ⟨134, 4, 8, 8, 24⟩,
  ⟨134, 128, 8, 8, 24⟩,
  ⟨134, 130, 8, 8, 32⟩,
  ⟨134, 132, 8, 8, 32⟩,
  ⟨135, 1, 8, 8, 32⟩,
  ⟨135, 2, 8, 8, 32⟩,
  ⟨135, 4, 8, 8, 32⟩,
  ⟨135, 5, 8, 8, 48⟩,
  ⟨135, 128, 8, 6, 32⟩,
  ⟨135, 129, 8, 8, 48⟩,
  ⟨135, 130, 8, 8, 48⟩,
  ⟨135, 132, 8, 8, 48⟩,
  ⟨135, 133, 8, 8, 48⟩,
  ⟨136, 8, 8, 8, 16⟩,
  ⟨136, 128, 8, 8, 16⟩,
  ⟨136, 136, 0, 8, 16⟩,
  ⟨137, 1, 8, 8, 24⟩,
  ⟨137, 8, 8, 8, 24⟩,
  ⟨137, 9, 8, 8, 32⟩,
  ⟨137, 128, 8, 8, 24⟩,
  ⟨137, 129, 8, 8, 32⟩,
  ⟨137, 136, 8, 8, 32⟩,
  ⟨137, 137, 0, 8, 24⟩,
  ⟨138, 2, 8, 8, 24⟩,
  ⟨138, 8, 8, 8, 24⟩,
  ⟨138, 10, 8, 8, 32⟩,
  ⟨138, 128, 8, 8, 24⟩,
  ⟨138, 130, 8, 8, 32⟩,
  ⟨138, 136, 8, 8, 32⟩,
  ⟨138, 138, 0, 8, 24⟩,
  ⟨139, 1, 8, 8, 32⟩,
  ⟨139, 2, 8, 8, 32⟩,
  ⟨139, 8, 8, 8, 32⟩,
  ⟨139, 9, 8, 8, 48⟩,
  ⟨139, 10, 8, 8, 48⟩,
  ⟨139, 128, 8, 8, 32⟩,
  ⟨139, 129, 8, 8, 48⟩,
  ⟨139, 130, 8, 8, 48⟩,
  ⟨139, 136, 8, 8, 48⟩,
  ⟨139, 137, 8, 8, 48⟩,
  ⟨139, 138, 8, 8, 48⟩,
  ⟨140, 4, 8, 8, 24⟩,
  ⟨140, 8, 8, 8, 24⟩,
  ⟨140, 128, 8, 8, 24⟩,
  ⟨140, 132, 8, 8, 32⟩,
  ⟨140, 136, 8, 8, 32⟩,
  ⟨141, 1, 8, 6, 32⟩,
  ⟨141, 4, 8, 8, 32⟩,
  ⟨141, 5, 8, 8, 48⟩,
  ⟨141, 8, 8, 8, 32⟩,
  ⟨141, 9, 8, 8, 48⟩,
  ⟨141, 128, 8, 8, 32⟩,
  ⟨141, 129, 8, 8, 48⟩,
  ⟨141, 132, 8, 8, 48⟩,
  ⟨141, 133, 8, 8, 48⟩,
  ⟨141, 136, 8, 8, 48⟩,
  ⟨141, 137, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range129Keys : erdos1011PriceS10A4L9Range129Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range129Domain 129 13 := by decide +kernel

theorem erdos1011PriceS10A4L9Range129Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range129Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range129 {R J : Nat}
    (hR : 129 ≤ R ∧ R < 142) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range129Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range129Keys erdos1011PriceS10A4L9Range129Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range129
