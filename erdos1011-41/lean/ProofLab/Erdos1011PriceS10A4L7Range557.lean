import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range557Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range557Table : List Erdos1011PriceWitness := [
  ⟨557, 1, 8, 6, 40⟩,
  ⟨557, 4, 8, 8, 40⟩,
  ⟨557, 5, 8, 8, 64⟩,
  ⟨557, 8, 8, 8, 40⟩,
  ⟨557, 9, 8, 8, 64⟩,
  ⟨557, 32, 8, 6, 40⟩,
  ⟨557, 33, 8, 8, 64⟩,
  ⟨557, 36, 8, 8, 64⟩,
  ⟨557, 37, 8, 8, 72⟩,
  ⟨557, 40, 8, 8, 64⟩,
  ⟨557, 41, 8, 8, 72⟩,
  ⟨557, 512, 8, 8, 40⟩,
  ⟨557, 513, 8, 8, 64⟩,
  ⟨557, 516, 6, 8, 64⟩,
  ⟨557, 517, 6, 8, 70⟩,
  ⟨557, 520, 6, 8, 64⟩,
  ⟨557, 521, 6, 8, 70⟩,
  ⟨557, 544, 8, 8, 64⟩,
  ⟨557, 545, 8, 8, 72⟩,
  ⟨557, 548, 6, 8, 70⟩,
  ⟨557, 549, 6, 8, 64⟩,
  ⟨557, 552, 6, 8, 70⟩,
  ⟨557, 553, 6, 8, 64⟩,
  ⟨558, 2, 8, 8, 40⟩,
  ⟨558, 4, 8, 8, 40⟩,
  ⟨558, 8, 8, 8, 40⟩,
  ⟨558, 10, 8, 8, 64⟩,
  ⟨558, 32, 8, 6, 40⟩,
  ⟨558, 34, 8, 8, 64⟩,
  ⟨558, 36, 8, 8, 64⟩,
  ⟨558, 40, 8, 8, 64⟩,
  ⟨558, 42, 8, 8, 72⟩,
  ⟨558, 512, 8, 8, 40⟩,
  ⟨558, 514, 8, 8, 64⟩,
  ⟨558, 516, 8, 8, 64⟩,
  ⟨558, 520, 8, 8, 64⟩,
  ⟨558, 522, 8, 8, 72⟩,
  ⟨558, 544, 8, 8, 64⟩,
  ⟨558, 546, 8, 8, 72⟩,
  ⟨558, 548, 6, 8, 72⟩,
  ⟨558, 552, 8, 8, 72⟩,
  ⟨558, 554, 8, 8, 64⟩,
  ⟨559, 1, 8, 6, 48⟩,
  ⟨559, 2, 8, 8, 48⟩,
  ⟨559, 4, 8, 8, 48⟩,
  ⟨559, 5, 8, 8, 80⟩,
  ⟨559, 8, 8, 6, 48⟩,
  ⟨559, 9, 8, 8, 80⟩,
  ⟨559, 10, 8, 8, 80⟩,
  ⟨559, 32, 8, 4, 46⟩,
  ⟨559, 33, 8, 6, 80⟩,
  ⟨559, 34, 8, 8, 80⟩,
  ⟨559, 36, 8, 8, 80⟩,
  ⟨559, 37, 6, 8, 96⟩,
  ⟨559, 40, 8, 6, 80⟩,
  ⟨559, 41, 8, 8, 96⟩,
  ⟨559, 42, 6, 8, 96⟩,
  ⟨559, 512, 8, 8, 48⟩,
  ⟨559, 513, 8, 8, 80⟩,
  ⟨559, 514, 6, 8, 76⟩,
  ⟨559, 516, 6, 8, 76⟩,
  ⟨559, 517, 6, 8, 88⟩,
  ⟨559, 520, 8, 8, 80⟩,
  ⟨559, 521, 6, 8, 94⟩,
  ⟨559, 522, 6, 8, 88⟩,
  ⟨559, 544, 8, 8, 80⟩,
  ⟨559, 545, 6, 8, 96⟩,
  ⟨559, 546, 6, 8, 90⟩,
  ⟨559, 548, 6, 8, 90⟩,
  ⟨559, 549, 6, 8, 90⟩,
  ⟨559, 552, 6, 8, 96⟩,
  ⟨559, 553, 6, 8, 96⟩,
  ⟨559, 554, 6, 8, 90⟩,
  ⟨560, 16, 8, 8, 24⟩,
  ⟨560, 32, 8, 8, 24⟩,
  ⟨560, 512, 8, 8, 24⟩,
  ⟨560, 528, 8, 8, 32⟩,
  ⟨560, 544, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range557Keys : erdos1011PriceS10A4L7Range557Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range557Domain 557 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range557Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range557Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range557 {R J : Nat}
    (hR : 557 ≤ R ∧ R < 561) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range557Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range557Keys erdos1011PriceS10A4L7Range557Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range557
