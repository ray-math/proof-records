import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range315Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range315Table : List Erdos1011PriceWitness := [
  ⟨315, 1, 6, 8, 46⟩,
  ⟨315, 2, 8, 6, 46⟩,
  ⟨315, 8, 8, 6, 46⟩,
  ⟨315, 9, 6, 8, 72⟩,
  ⟨315, 10, 6, 6, 76⟩,
  ⟨315, 16, 6, 8, 46⟩,
  ⟨315, 17, 6, 8, 72⟩,
  ⟨315, 18, 6, 8, 72⟩,
  ⟨315, 32, 6, 6, 48⟩,
  ⟨315, 33, 6, 8, 72⟩,
  ⟨315, 34, 6, 6, 74⟩,
  ⟨315, 40, 6, 6, 74⟩,
  ⟨315, 41, 6, 8, 88⟩,
  ⟨315, 42, 6, 8, 90⟩,
  ⟨315, 256, 6, 6, 48⟩,
  ⟨315, 258, 6, 6, 74⟩,
  ⟨315, 264, 6, 6, 74⟩,
  ⟨315, 266, 6, 8, 90⟩,
  ⟨315, 272, 6, 8, 72⟩,
  ⟨315, 274, 6, 8, 88⟩,
  ⟨315, 288, 6, 8, 72⟩,
  ⟨315, 290, 6, 8, 86⟩,
  ⟨315, 296, 6, 8, 86⟩,
  ⟨315, 298, 6, 8, 94⟩,
  ⟨316, 4, 8, 8, 40⟩,
  ⟨316, 8, 8, 8, 40⟩,
  ⟨316, 16, 8, 8, 40⟩,
  ⟨316, 20, 8, 8, 68⟩,
  ⟨316, 32, 8, 8, 40⟩,
  ⟨316, 36, 8, 8, 66⟩,
  ⟨316, 40, 8, 8, 68⟩,
  ⟨316, 256, 8, 6, 40⟩,
  ⟨316, 260, 8, 8, 64⟩,
  ⟨316, 264, 8, 8, 66⟩,
  ⟨316, 272, 8, 8, 66⟩,
  ⟨316, 276, 6, 10, 78⟩,
  ⟨316, 288, 8, 8, 64⟩,
  ⟨316, 292, 8, 8, 74⟩,
  ⟨316, 296, 6, 10, 78⟩,
  ⟨317, 1, 8, 6, 46⟩,
  ⟨317, 4, 8, 6, 46⟩,
  ⟨317, 5, 6, 6, 76⟩,
  ⟨317, 8, 6, 8, 46⟩,
  ⟨317, 9, 6, 8, 72⟩,
  ⟨317, 16, 6, 8, 46⟩,
  ⟨317, 17, 6, 8, 72⟩,
  ⟨317, 20, 6, 8, 72⟩,
  ⟨317, 21, 6, 8, 90⟩,
  ⟨317, 32, 6, 6, 48⟩,
  ⟨317, 33, 6, 6, 74⟩,
  ⟨317, 36, 6, 6, 74⟩,
  ⟨317, 37, 6, 8, 90⟩,
  ⟨317, 40, 6, 8, 72⟩,
  ⟨317, 41, 6, 8, 88⟩,
  ⟨317, 256, 6, 6, 48⟩,
  ⟨317, 260, 6, 6, 74⟩,
  ⟨317, 264, 6, 8, 72⟩,
  ⟨317, 272, 6, 8, 72⟩,
  ⟨317, 276, 6, 8, 88⟩,
  ⟨317, 288, 6, 8, 72⟩,
  ⟨317, 292, 6, 8, 86⟩,
  ⟨317, 296, 6, 8, 88⟩]

theorem erdos1011PriceS10A5L9Range315Keys : erdos1011PriceS10A5L9Range315Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range315Domain 315 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range315Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range315Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range315 {R J : Nat}
    (hR : 315 ≤ R ∧ R < 318) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range315Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range315Keys erdos1011PriceS10A5L9Range315Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range315
