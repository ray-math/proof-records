import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range687Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range687Table : List Erdos1011PriceWitness := [
  ⟨687, 1, 6, 4, 48⟩,
  ⟨687, 2, 6, 6, 48⟩,
  ⟨687, 4, 6, 6, 48⟩,
  ⟨687, 5, 5, 6, 79⟩,
  ⟨687, 8, 6, 4, 48⟩,
  ⟨687, 9, 6, 6, 78⟩,
  ⟨687, 10, 5, 6, 79⟩,
  ⟨687, 32, 6, 2, 46⟩,
  ⟨687, 33, 6, 4, 76⟩,
  ⟨687, 34, 5, 6, 78⟩,
  ⟨687, 36, 5, 6, 78⟩,
  ⟨687, 37, 4, 6, 94⟩,
  ⟨687, 40, 6, 4, 78⟩,
  ⟨687, 41, 5, 6, 96⟩,
  ⟨687, 42, 4, 6, 96⟩,
  ⟨687, 128, 6, 2, 46⟩,
  ⟨687, 129, 6, 4, 78⟩,
  ⟨687, 130, 5, 6, 78⟩,
  ⟨687, 132, 5, 6, 78⟩,
  ⟨687, 133, 4, 6, 96⟩,
  ⟨687, 136, 6, 4, 76⟩,
  ⟨687, 137, 5, 6, 96⟩,
  ⟨687, 138, 4, 6, 94⟩,
  ⟨687, 160, 6, 4, 74⟩,
  ⟨687, 161, 6, 4, 96⟩,
  ⟨687, 162, 4, 6, 94⟩,
  ⟨687, 164, 4, 6, 94⟩,
  ⟨687, 165, 4, 6, 104⟩,
  ⟨687, 168, 6, 4, 96⟩,
  ⟨687, 169, 5, 6, 104⟩,
  ⟨687, 170, 4, 6, 104⟩,
  ⟨687, 512, 6, 6, 48⟩,
  ⟨687, 513, 4, 6, 78⟩,
  ⟨687, 514, 4, 8, 72⟩,
  ⟨687, 516, 4, 8, 72⟩,
  ⟨687, 517, 4, 8, 88⟩,
  ⟨687, 520, 4, 6, 78⟩,
  ⟨687, 521, 4, 8, 92⟩,
  ⟨687, 522, 4, 8, 88⟩,
  ⟨687, 544, 4, 6, 78⟩,
  ⟨687, 545, 4, 6, 92⟩,
  ⟨687, 546, 4, 8, 88⟩,
  ⟨687, 548, 4, 8, 88⟩,
  ⟨687, 549, 4, 8, 96⟩,
  ⟨687, 552, 4, 6, 94⟩,
  ⟨687, 553, 4, 8, 100⟩,
  ⟨687, 554, 4, 8, 98⟩,
  ⟨687, 640, 4, 6, 78⟩,
  ⟨687, 641, 4, 6, 94⟩,
  ⟨687, 642, 4, 8, 88⟩,
  ⟨687, 644, 4, 8, 88⟩,
  ⟨687, 645, 4, 8, 98⟩,
  ⟨687, 648, 4, 6, 92⟩,
  ⟨687, 649, 4, 8, 100⟩,
  ⟨687, 650, 4, 8, 96⟩,
  ⟨687, 672, 4, 6, 92⟩,
  ⟨687, 673, 4, 6, 102⟩,
  ⟨687, 674, 4, 8, 96⟩,
  ⟨687, 676, 4, 8, 96⟩,
  ⟨687, 677, 4, 8, 100⟩,
  ⟨687, 680, 4, 6, 102⟩,
  ⟨687, 681, 4, 8, 102⟩,
  ⟨687, 682, 4, 8, 100⟩,
  ⟨688, 16, 8, 8, 34⟩,
  ⟨688, 32, 8, 6, 34⟩,
  ⟨688, 128, 8, 6, 32⟩,
  ⟨688, 144, 8, 8, 50⟩,
  ⟨688, 160, 8, 8, 50⟩,
  ⟨688, 512, 8, 8, 34⟩,
  ⟨688, 528, 6, 10, 46⟩,
  ⟨688, 544, 6, 8, 50⟩,
  ⟨688, 640, 6, 8, 50⟩,
  ⟨688, 656, 6, 10, 50⟩,
  ⟨688, 672, 6, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range687Keys : erdos1011PriceS10A5L9Range687Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range687Domain 687 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range687Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range687Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range687 {R J : Nat}
    (hR : 687 ≤ R ∧ R < 689) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range687Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range687Keys erdos1011PriceS10A5L9Range687Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range687
