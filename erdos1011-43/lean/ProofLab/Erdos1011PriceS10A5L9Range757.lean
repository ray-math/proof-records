import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range757Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range757Table : List Erdos1011PriceWitness := [
  ⟨757, 1, 6, 2, 46⟩,
  ⟨757, 4, 6, 2, 46⟩,
  ⟨757, 5, 6, 4, 74⟩,
  ⟨757, 16, 6, 4, 48⟩,
  ⟨757, 17, 6, 4, 76⟩,
  ⟨757, 20, 6, 4, 78⟩,
  ⟨757, 21, 6, 4, 96⟩,
  ⟨757, 32, 6, 6, 48⟩,
  ⟨757, 33, 5, 6, 78⟩,
  ⟨757, 36, 5, 6, 78⟩,
  ⟨757, 37, 4, 6, 94⟩,
  ⟨757, 64, 6, 6, 48⟩,
  ⟨757, 65, 5, 6, 78⟩,
  ⟨757, 68, 5, 6, 78⟩,
  ⟨757, 69, 4, 6, 94⟩,
  ⟨757, 80, 5, 6, 79⟩,
  ⟨757, 81, 4, 6, 94⟩,
  ⟨757, 84, 4, 6, 96⟩,
  ⟨757, 85, 4, 6, 104⟩,
  ⟨757, 128, 6, 4, 48⟩,
  ⟨757, 129, 6, 4, 78⟩,
  ⟨757, 132, 6, 4, 76⟩,
  ⟨757, 133, 6, 4, 96⟩,
  ⟨757, 144, 6, 6, 78⟩,
  ⟨757, 145, 5, 6, 96⟩,
  ⟨757, 148, 5, 6, 96⟩,
  ⟨757, 149, 5, 6, 104⟩,
  ⟨757, 160, 5, 6, 79⟩,
  ⟨757, 161, 4, 6, 96⟩,
  ⟨757, 164, 4, 6, 94⟩,
  ⟨757, 165, 4, 6, 104⟩,
  ⟨757, 512, 6, 6, 48⟩,
  ⟨757, 513, 4, 6, 78⟩,
  ⟨757, 516, 4, 6, 78⟩,
  ⟨757, 517, 4, 6, 92⟩,
  ⟨757, 528, 4, 6, 78⟩,
  ⟨757, 529, 4, 6, 92⟩,
  ⟨757, 532, 4, 6, 94⟩,
  ⟨757, 533, 4, 6, 102⟩,
  ⟨757, 544, 4, 8, 72⟩,
  ⟨757, 545, 4, 8, 88⟩,
  ⟨757, 548, 4, 8, 88⟩,
  ⟨757, 549, 4, 8, 96⟩,
  ⟨757, 576, 4, 8, 72⟩,
  ⟨757, 577, 4, 8, 88⟩,
  ⟨757, 580, 4, 8, 88⟩,
  ⟨757, 581, 4, 8, 96⟩,
  ⟨757, 592, 4, 8, 88⟩,
  ⟨757, 593, 4, 8, 96⟩,
  ⟨757, 596, 4, 8, 98⟩,
  ⟨757, 597, 4, 8, 100⟩,
  ⟨757, 640, 4, 6, 78⟩,
  ⟨757, 641, 4, 6, 94⟩,
  ⟨757, 644, 4, 6, 92⟩,
  ⟨757, 645, 4, 6, 102⟩,
  ⟨757, 656, 4, 8, 92⟩,
  ⟨757, 657, 4, 8, 100⟩,
  ⟨757, 660, 4, 8, 100⟩,
  ⟨757, 661, 4, 8, 102⟩,
  ⟨757, 672, 4, 8, 88⟩,
  ⟨757, 673, 4, 8, 98⟩,
  ⟨757, 676, 4, 8, 96⟩,
  ⟨757, 677, 4, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range757Keys : erdos1011PriceS10A5L9Range757Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range757Domain 757 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range757Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range757Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range757 {R J : Nat}
    (hR : 757 ≤ R ∧ R < 758) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range757Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range757Keys erdos1011PriceS10A5L9Range757Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range757
