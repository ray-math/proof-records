import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range95Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range95Table : List Erdos1011PriceWitness := [
  ⟨95, 1, 8, 6, 48⟩,
  ⟨95, 2, 6, 8, 48⟩,
  ⟨95, 4, 6, 8, 48⟩,
  ⟨95, 5, 6, 8, 72⟩,
  ⟨95, 8, 6, 8, 48⟩,
  ⟨95, 9, 6, 8, 72⟩,
  ⟨95, 10, 6, 8, 70⟩,
  ⟨95, 16, 8, 6, 46⟩,
  ⟨95, 17, 6, 6, 76⟩,
  ⟨95, 18, 6, 8, 74⟩,
  ⟨95, 20, 6, 8, 74⟩,
  ⟨95, 21, 6, 8, 86⟩,
  ⟨95, 64, 8, 4, 46⟩,
  ⟨95, 65, 6, 6, 74⟩,
  ⟨95, 66, 6, 8, 74⟩,
  ⟨95, 68, 6, 8, 74⟩,
  ⟨95, 69, 6, 8, 86⟩,
  ⟨95, 72, 6, 8, 74⟩,
  ⟨95, 73, 6, 8, 86⟩,
  ⟨95, 74, 6, 8, 84⟩,
  ⟨95, 80, 6, 6, 76⟩,
  ⟨95, 81, 6, 8, 90⟩,
  ⟨95, 82, 6, 8, 88⟩,
  ⟨95, 84, 6, 8, 88⟩,
  ⟨95, 85, 6, 8, 88⟩,
  ⟨96, 32, 8, 8, 16⟩,
  ⟨96, 64, 8, 8, 16⟩,
  ⟨97, 1, 8, 8, 24⟩,
  ⟨97, 32, 8, 8, 24⟩,
  ⟨97, 33, 8, 8, 32⟩,
  ⟨97, 64, 8, 8, 24⟩,
  ⟨97, 65, 8, 8, 32⟩,
  ⟨98, 2, 8, 8, 24⟩,
  ⟨98, 32, 8, 8, 24⟩,
  ⟨98, 34, 8, 8, 32⟩,
  ⟨98, 64, 8, 8, 24⟩,
  ⟨98, 66, 8, 8, 32⟩,
  ⟨99, 1, 8, 8, 32⟩,
  ⟨99, 2, 8, 8, 32⟩,
  ⟨99, 32, 8, 8, 32⟩,
  ⟨99, 33, 8, 8, 48⟩,
  ⟨99, 34, 8, 8, 48⟩,
  ⟨99, 64, 8, 8, 32⟩,
  ⟨99, 65, 8, 8, 48⟩,
  ⟨99, 66, 8, 8, 48⟩,
  ⟨100, 4, 8, 8, 24⟩,
  ⟨100, 32, 8, 8, 24⟩,
  ⟨100, 36, 8, 8, 32⟩,
  ⟨100, 64, 8, 8, 24⟩,
  ⟨100, 68, 8, 8, 32⟩,
  ⟨101, 1, 8, 8, 32⟩,
  ⟨101, 4, 8, 8, 32⟩,
  ⟨101, 5, 8, 8, 48⟩,
  ⟨101, 32, 8, 8, 32⟩,
  ⟨101, 33, 8, 8, 48⟩,
  ⟨101, 36, 8, 8, 48⟩,
  ⟨101, 37, 8, 8, 48⟩,
  ⟨101, 64, 8, 8, 32⟩,
  ⟨101, 65, 8, 8, 48⟩,
  ⟨101, 68, 8, 8, 48⟩,
  ⟨101, 69, 8, 8, 48⟩,
  ⟨102, 2, 8, 8, 32⟩,
  ⟨102, 4, 8, 8, 32⟩,
  ⟨102, 32, 8, 8, 32⟩,
  ⟨102, 34, 8, 8, 48⟩,
  ⟨102, 36, 8, 8, 48⟩,
  ⟨102, 64, 8, 8, 32⟩,
  ⟨102, 66, 8, 8, 48⟩,
  ⟨102, 68, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range95Keys : erdos1011PriceS10A4L9Range95Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range95Domain 95 8 := by decide +kernel

theorem erdos1011PriceS10A4L9Range95Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range95Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range95 {R J : Nat}
    (hR : 95 ≤ R ∧ R < 103) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range95Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range95Keys erdos1011PriceS10A4L9Range95Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range95
