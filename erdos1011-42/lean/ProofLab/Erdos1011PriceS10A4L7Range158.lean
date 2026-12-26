import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range158Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range158Table : List Erdos1011PriceWitness := [
  ⟨158, 2, 8, 8, 40⟩,
  ⟨158, 4, 8, 8, 40⟩,
  ⟨158, 8, 8, 8, 40⟩,
  ⟨158, 10, 8, 8, 64⟩,
  ⟨158, 16, 8, 8, 40⟩,
  ⟨158, 18, 8, 8, 64⟩,
  ⟨158, 20, 8, 8, 64⟩,
  ⟨158, 128, 8, 8, 40⟩,
  ⟨158, 130, 8, 8, 64⟩,
  ⟨158, 132, 8, 8, 64⟩,
  ⟨158, 136, 8, 8, 64⟩,
  ⟨158, 138, 8, 8, 72⟩,
  ⟨158, 144, 8, 8, 64⟩,
  ⟨158, 146, 8, 8, 72⟩,
  ⟨158, 148, 8, 8, 72⟩,
  ⟨159, 1, 8, 6, 48⟩,
  ⟨159, 2, 8, 8, 48⟩,
  ⟨159, 4, 8, 8, 48⟩,
  ⟨159, 5, 6, 8, 78⟩,
  ⟨159, 8, 8, 8, 48⟩,
  ⟨159, 9, 6, 8, 78⟩,
  ⟨159, 10, 6, 8, 76⟩,
  ⟨159, 16, 8, 6, 48⟩,
  ⟨159, 17, 6, 8, 80⟩,
  ⟨159, 18, 6, 8, 78⟩,
  ⟨159, 20, 6, 8, 78⟩,
  ⟨159, 21, 6, 8, 90⟩,
  ⟨159, 128, 8, 8, 48⟩,
  ⟨159, 129, 6, 8, 78⟩,
  ⟨159, 130, 6, 8, 76⟩,
  ⟨159, 132, 6, 8, 76⟩,
  ⟨159, 133, 6, 8, 88⟩,
  ⟨159, 136, 6, 8, 76⟩,
  ⟨159, 137, 6, 8, 88⟩,
  ⟨159, 138, 6, 8, 86⟩,
  ⟨159, 144, 6, 8, 78⟩,
  ⟨159, 145, 6, 8, 90⟩,
  ⟨159, 146, 6, 8, 88⟩,
  ⟨159, 148, 6, 8, 88⟩,
  ⟨159, 149, 6, 8, 88⟩,
  ⟨160, 32, 8, 8, 16⟩,
  ⟨160, 128, 8, 8, 16⟩,
  ⟨160, 160, 0, 8, 16⟩,
  ⟨161, 1, 8, 8, 24⟩,
  ⟨161, 32, 8, 8, 24⟩,
  ⟨161, 33, 8, 8, 32⟩,
  ⟨161, 128, 8, 8, 24⟩,
  ⟨161, 129, 8, 8, 32⟩,
  ⟨161, 160, 8, 8, 32⟩,
  ⟨161, 161, 0, 8, 24⟩,
  ⟨162, 2, 8, 8, 24⟩,
  ⟨162, 32, 8, 8, 24⟩,
  ⟨162, 34, 8, 8, 32⟩,
  ⟨162, 128, 8, 8, 24⟩,
  ⟨162, 130, 8, 8, 32⟩,
  ⟨162, 160, 8, 8, 32⟩,
  ⟨162, 162, 0, 8, 24⟩,
  ⟨163, 1, 8, 8, 32⟩,
  ⟨163, 2, 8, 8, 32⟩,
  ⟨163, 32, 8, 8, 32⟩,
  ⟨163, 33, 8, 8, 48⟩,
  ⟨163, 34, 8, 8, 48⟩,
  ⟨163, 128, 8, 8, 32⟩,
  ⟨163, 129, 8, 8, 48⟩,
  ⟨163, 130, 8, 8, 48⟩,
  ⟨163, 160, 8, 8, 48⟩,
  ⟨163, 161, 8, 8, 48⟩,
  ⟨163, 162, 8, 8, 48⟩,
  ⟨164, 4, 8, 8, 24⟩,
  ⟨164, 32, 8, 8, 24⟩,
  ⟨164, 36, 8, 8, 32⟩,
  ⟨164, 128, 8, 8, 24⟩,
  ⟨164, 132, 8, 8, 32⟩,
  ⟨164, 160, 8, 8, 32⟩,
  ⟨164, 164, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range158Keys : erdos1011PriceS10A4L7Range158Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range158Domain 158 7 := by decide +kernel

theorem erdos1011PriceS10A4L7Range158Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range158Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range158 {R J : Nat}
    (hR : 158 ≤ R ∧ R < 165) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range158Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range158Keys erdos1011PriceS10A4L7Range158Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range158
