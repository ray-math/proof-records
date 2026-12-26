import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range194Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range194Table : List Erdos1011PriceWitness := [
  ⟨194, 2, 8, 8, 24⟩,
  ⟨194, 64, 8, 8, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 8, 8, 24⟩,
  ⟨194, 130, 8, 8, 32⟩,
  ⟨194, 192, 8, 8, 32⟩,
  ⟨194, 194, 0, 8, 24⟩,
  ⟨195, 1, 8, 8, 32⟩,
  ⟨195, 2, 8, 8, 32⟩,
  ⟨195, 64, 8, 8, 32⟩,
  ⟨195, 66, 8, 8, 48⟩,
  ⟨195, 128, 8, 8, 32⟩,
  ⟨195, 129, 8, 8, 48⟩,
  ⟨195, 130, 8, 8, 48⟩,
  ⟨195, 192, 8, 8, 48⟩,
  ⟨195, 194, 8, 8, 48⟩,
  ⟨196, 4, 8, 8, 24⟩,
  ⟨196, 64, 8, 8, 24⟩,
  ⟨196, 68, 8, 8, 32⟩,
  ⟨196, 128, 8, 8, 24⟩,
  ⟨196, 132, 8, 8, 32⟩,
  ⟨196, 192, 8, 8, 32⟩,
  ⟨196, 196, 0, 8, 24⟩,
  ⟨197, 1, 8, 8, 32⟩,
  ⟨197, 4, 8, 8, 32⟩,
  ⟨197, 5, 8, 8, 48⟩,
  ⟨197, 64, 8, 8, 32⟩,
  ⟨197, 68, 8, 8, 48⟩,
  ⟨197, 128, 8, 8, 32⟩,
  ⟨197, 129, 8, 8, 48⟩,
  ⟨197, 132, 8, 8, 48⟩,
  ⟨197, 133, 8, 8, 48⟩,
  ⟨197, 192, 8, 8, 48⟩,
  ⟨197, 196, 8, 8, 48⟩,
  ⟨198, 2, 8, 8, 32⟩,
  ⟨198, 4, 8, 8, 32⟩,
  ⟨198, 64, 8, 8, 32⟩,
  ⟨198, 66, 8, 8, 48⟩,
  ⟨198, 68, 8, 8, 48⟩,
  ⟨198, 128, 8, 8, 32⟩,
  ⟨198, 130, 8, 8, 48⟩,
  ⟨198, 132, 8, 8, 48⟩,
  ⟨198, 192, 8, 8, 48⟩,
  ⟨198, 194, 8, 8, 48⟩,
  ⟨198, 196, 8, 8, 48⟩,
  ⟨199, 1, 8, 8, 40⟩,
  ⟨199, 2, 8, 8, 40⟩,
  ⟨199, 4, 8, 8, 40⟩,
  ⟨199, 5, 8, 8, 64⟩,
  ⟨199, 64, 8, 8, 40⟩,
  ⟨199, 66, 8, 8, 64⟩,
  ⟨199, 68, 8, 8, 64⟩,
  ⟨199, 128, 8, 8, 40⟩,
  ⟨199, 129, 8, 8, 64⟩,
  ⟨199, 130, 8, 8, 64⟩,
  ⟨199, 132, 8, 8, 64⟩,
  ⟨199, 133, 8, 8, 72⟩,
  ⟨199, 192, 8, 8, 64⟩,
  ⟨199, 194, 8, 8, 72⟩,
  ⟨199, 196, 8, 8, 72⟩,
  ⟨200, 8, 8, 8, 24⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 8, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 8, 8, 32⟩,
  ⟨200, 192, 8, 8, 32⟩,
  ⟨200, 200, 0, 8, 24⟩,
  ⟨201, 1, 8, 8, 32⟩,
  ⟨201, 8, 8, 8, 32⟩,
  ⟨201, 9, 8, 8, 48⟩,
  ⟨201, 64, 8, 8, 32⟩,
  ⟨201, 72, 8, 8, 48⟩,
  ⟨201, 128, 8, 8, 32⟩,
  ⟨201, 129, 8, 8, 48⟩,
  ⟨201, 136, 8, 8, 48⟩,
  ⟨201, 137, 8, 8, 48⟩,
  ⟨201, 192, 8, 8, 48⟩,
  ⟨201, 200, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range194Keys : erdos1011PriceS10A4L7Range194Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range194Domain 194 8 := by decide +kernel

theorem erdos1011PriceS10A4L7Range194Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range194Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range194 {R J : Nat}
    (hR : 194 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range194Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range194Keys erdos1011PriceS10A4L7Range194Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range194
