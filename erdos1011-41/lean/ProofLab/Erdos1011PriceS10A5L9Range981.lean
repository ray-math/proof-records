import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range981Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range981Table : List Erdos1011PriceWitness := [
  ⟨981, 1, 6, 4, 48⟩,
  ⟨981, 4, 6, 2, 46⟩,
  ⟨981, 5, 6, 4, 78⟩,
  ⟨981, 16, 6, 2, 46⟩,
  ⟨981, 17, 6, 4, 76⟩,
  ⟨981, 20, 6, 4, 74⟩,
  ⟨981, 21, 6, 4, 96⟩,
  ⟨981, 64, 6, 4, 48⟩,
  ⟨981, 65, 6, 6, 78⟩,
  ⟨981, 68, 6, 4, 76⟩,
  ⟨981, 69, 5, 6, 96⟩,
  ⟨981, 80, 6, 4, 78⟩,
  ⟨981, 81, 5, 6, 96⟩,
  ⟨981, 84, 6, 4, 96⟩,
  ⟨981, 85, 5, 6, 104⟩,
  ⟨981, 128, 6, 6, 48⟩,
  ⟨981, 129, 5, 6, 79⟩,
  ⟨981, 132, 5, 6, 78⟩,
  ⟨981, 133, 4, 6, 96⟩,
  ⟨981, 144, 5, 6, 78⟩,
  ⟨981, 145, 4, 6, 94⟩,
  ⟨981, 148, 4, 6, 94⟩,
  ⟨981, 149, 4, 6, 104⟩,
  ⟨981, 256, 6, 6, 48⟩,
  ⟨981, 260, 5, 6, 78⟩,
  ⟨981, 272, 5, 6, 78⟩,
  ⟨981, 276, 4, 6, 94⟩,
  ⟨981, 320, 5, 6, 79⟩,
  ⟨981, 324, 4, 6, 94⟩,
  ⟨981, 336, 4, 6, 96⟩,
  ⟨981, 340, 4, 6, 104⟩,
  ⟨981, 512, 6, 6, 48⟩,
  ⟨981, 513, 4, 6, 78⟩,
  ⟨981, 516, 4, 6, 78⟩,
  ⟨981, 517, 4, 6, 94⟩,
  ⟨981, 528, 4, 6, 78⟩,
  ⟨981, 529, 4, 6, 92⟩,
  ⟨981, 532, 4, 6, 92⟩,
  ⟨981, 533, 4, 6, 102⟩,
  ⟨981, 576, 4, 6, 78⟩,
  ⟨981, 577, 4, 8, 92⟩,
  ⟨981, 580, 4, 6, 92⟩,
  ⟨981, 581, 4, 8, 100⟩,
  ⟨981, 592, 4, 6, 94⟩,
  ⟨981, 593, 4, 8, 100⟩,
  ⟨981, 596, 4, 6, 102⟩,
  ⟨981, 597, 4, 8, 102⟩,
  ⟨981, 640, 4, 8, 72⟩,
  ⟨981, 641, 4, 8, 88⟩,
  ⟨981, 644, 4, 8, 88⟩,
  ⟨981, 645, 4, 8, 98⟩,
  ⟨981, 656, 4, 8, 88⟩,
  ⟨981, 657, 4, 8, 96⟩,
  ⟨981, 660, 4, 8, 96⟩,
  ⟨981, 661, 4, 8, 100⟩,
  ⟨981, 768, 4, 8, 72⟩,
  ⟨981, 772, 4, 8, 88⟩,
  ⟨981, 784, 4, 8, 88⟩,
  ⟨981, 788, 4, 8, 96⟩,
  ⟨981, 832, 4, 8, 88⟩,
  ⟨981, 836, 4, 8, 96⟩,
  ⟨981, 848, 4, 8, 98⟩,
  ⟨981, 852, 4, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range981Keys : erdos1011PriceS10A5L9Range981Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range981Domain 981 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range981Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range981Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range981 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range981Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range981Keys erdos1011PriceS10A5L9Range981Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range981
