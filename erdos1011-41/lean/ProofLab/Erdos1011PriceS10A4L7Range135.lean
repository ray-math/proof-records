import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range135Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range135Table : List Erdos1011PriceWitness := [
  ⟨135, 1, 8, 8, 32⟩,
  ⟨135, 2, 8, 8, 32⟩,
  ⟨135, 4, 8, 8, 32⟩,
  ⟨135, 5, 8, 8, 48⟩,
  ⟨135, 128, 8, 8, 32⟩,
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
  ⟨141, 1, 8, 8, 32⟩,
  ⟨141, 4, 8, 8, 32⟩,
  ⟨141, 5, 8, 8, 48⟩,
  ⟨141, 8, 8, 8, 32⟩,
  ⟨141, 9, 8, 8, 48⟩,
  ⟨141, 128, 8, 8, 32⟩,
  ⟨141, 129, 8, 8, 48⟩,
  ⟨141, 132, 8, 8, 48⟩,
  ⟨141, 133, 8, 8, 48⟩,
  ⟨141, 136, 8, 8, 48⟩,
  ⟨141, 137, 8, 8, 48⟩,
  ⟨142, 2, 8, 8, 32⟩,
  ⟨142, 4, 8, 8, 32⟩,
  ⟨142, 8, 8, 8, 32⟩,
  ⟨142, 10, 8, 8, 48⟩,
  ⟨142, 128, 8, 8, 32⟩,
  ⟨142, 130, 8, 8, 48⟩,
  ⟨142, 132, 8, 8, 48⟩,
  ⟨142, 136, 8, 8, 48⟩,
  ⟨142, 138, 8, 8, 48⟩,
  ⟨143, 1, 8, 8, 40⟩,
  ⟨143, 2, 8, 8, 40⟩,
  ⟨143, 4, 8, 8, 40⟩,
  ⟨143, 5, 8, 8, 64⟩,
  ⟨143, 8, 8, 8, 40⟩,
  ⟨143, 9, 8, 8, 64⟩,
  ⟨143, 10, 8, 8, 64⟩,
  ⟨143, 128, 8, 8, 40⟩,
  ⟨143, 129, 8, 8, 64⟩,
  ⟨143, 130, 8, 8, 64⟩,
  ⟨143, 132, 8, 8, 64⟩,
  ⟨143, 133, 8, 8, 72⟩,
  ⟨143, 136, 8, 8, 64⟩,
  ⟨143, 137, 8, 8, 72⟩,
  ⟨143, 138, 8, 8, 72⟩,
  ⟨144, 16, 8, 8, 16⟩,
  ⟨144, 128, 8, 8, 16⟩,
  ⟨144, 144, 0, 8, 16⟩]

theorem erdos1011PriceS10A4L7Range135Keys : erdos1011PriceS10A4L7Range135Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range135Domain 135 10 := by decide +kernel

theorem erdos1011PriceS10A4L7Range135Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range135Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range135 {R J : Nat}
    (hR : 135 ≤ R ∧ R < 145) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range135Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range135Keys erdos1011PriceS10A4L7Range135Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range135
