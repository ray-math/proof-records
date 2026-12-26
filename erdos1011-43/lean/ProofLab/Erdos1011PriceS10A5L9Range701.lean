import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range701Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range701Table : List Erdos1011PriceWitness := [
  ⟨701, 1, 6, 2, 46⟩,
  ⟨701, 4, 6, 4, 48⟩,
  ⟨701, 5, 6, 4, 78⟩,
  ⟨701, 8, 6, 6, 48⟩,
  ⟨701, 9, 5, 6, 78⟩,
  ⟨701, 16, 6, 6, 48⟩,
  ⟨701, 17, 5, 6, 78⟩,
  ⟨701, 20, 5, 6, 79⟩,
  ⟨701, 21, 4, 6, 96⟩,
  ⟨701, 32, 6, 4, 48⟩,
  ⟨701, 33, 6, 4, 76⟩,
  ⟨701, 36, 6, 6, 78⟩,
  ⟨701, 37, 5, 6, 96⟩,
  ⟨701, 40, 5, 6, 79⟩,
  ⟨701, 41, 4, 6, 94⟩,
  ⟨701, 128, 6, 2, 46⟩,
  ⟨701, 129, 6, 4, 74⟩,
  ⟨701, 132, 6, 4, 76⟩,
  ⟨701, 133, 6, 4, 96⟩,
  ⟨701, 136, 5, 6, 78⟩,
  ⟨701, 137, 4, 6, 94⟩,
  ⟨701, 144, 5, 6, 78⟩,
  ⟨701, 145, 4, 6, 94⟩,
  ⟨701, 148, 4, 6, 94⟩,
  ⟨701, 149, 4, 6, 104⟩,
  ⟨701, 160, 6, 4, 78⟩,
  ⟨701, 161, 6, 4, 96⟩,
  ⟨701, 164, 5, 6, 96⟩,
  ⟨701, 165, 5, 6, 104⟩,
  ⟨701, 168, 4, 6, 96⟩,
  ⟨701, 169, 4, 6, 104⟩,
  ⟨701, 512, 6, 6, 48⟩,
  ⟨701, 513, 4, 6, 78⟩,
  ⟨701, 516, 4, 6, 78⟩,
  ⟨701, 517, 4, 6, 94⟩,
  ⟨701, 520, 4, 8, 72⟩,
  ⟨701, 521, 4, 8, 88⟩,
  ⟨701, 528, 4, 8, 72⟩,
  ⟨701, 529, 4, 8, 88⟩,
  ⟨701, 532, 4, 8, 88⟩,
  ⟨701, 533, 4, 8, 98⟩,
  ⟨701, 544, 4, 6, 78⟩,
  ⟨701, 545, 4, 6, 92⟩,
  ⟨701, 548, 4, 8, 92⟩,
  ⟨701, 549, 4, 8, 100⟩,
  ⟨701, 552, 4, 8, 88⟩,
  ⟨701, 553, 4, 8, 96⟩,
  ⟨701, 640, 4, 6, 78⟩,
  ⟨701, 641, 4, 6, 92⟩,
  ⟨701, 644, 4, 6, 92⟩,
  ⟨701, 645, 4, 6, 102⟩,
  ⟨701, 648, 4, 8, 88⟩,
  ⟨701, 649, 4, 8, 96⟩,
  ⟨701, 656, 4, 8, 88⟩,
  ⟨701, 657, 4, 8, 96⟩,
  ⟨701, 660, 4, 8, 96⟩,
  ⟨701, 661, 4, 8, 100⟩,
  ⟨701, 672, 4, 6, 94⟩,
  ⟨701, 673, 4, 6, 102⟩,
  ⟨701, 676, 4, 8, 100⟩,
  ⟨701, 677, 4, 8, 102⟩,
  ⟨701, 680, 4, 8, 98⟩,
  ⟨701, 681, 4, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range701Keys : erdos1011PriceS10A5L9Range701Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range701Domain 701 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range701Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range701Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range701 {R J : Nat}
    (hR : 701 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range701Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range701Keys erdos1011PriceS10A5L9Range701Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range701
