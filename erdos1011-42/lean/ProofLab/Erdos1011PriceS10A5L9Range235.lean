import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range235Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 8, 6, 50⟩,
  ⟨235, 2, 8, 6, 50⟩,
  ⟨235, 8, 8, 4, 48⟩,
  ⟨235, 9, 6, 6, 80⟩,
  ⟨235, 10, 6, 6, 82⟩,
  ⟨235, 32, 8, 6, 50⟩,
  ⟨235, 33, 6, 8, 80⟩,
  ⟨235, 34, 6, 8, 80⟩,
  ⟨235, 40, 6, 6, 82⟩,
  ⟨235, 41, 6, 8, 94⟩,
  ⟨235, 42, 6, 8, 96⟩,
  ⟨235, 64, 6, 8, 48⟩,
  ⟨235, 65, 6, 8, 74⟩,
  ⟨235, 66, 6, 8, 74⟩,
  ⟨235, 72, 6, 8, 74⟩,
  ⟨235, 73, 6, 8, 88⟩,
  ⟨235, 74, 6, 8, 90⟩,
  ⟨235, 128, 8, 6, 50⟩,
  ⟨235, 129, 6, 8, 82⟩,
  ⟨235, 130, 6, 8, 80⟩,
  ⟨235, 136, 6, 6, 80⟩,
  ⟨235, 137, 6, 8, 96⟩,
  ⟨235, 138, 6, 8, 94⟩,
  ⟨235, 160, 6, 8, 80⟩,
  ⟨235, 161, 6, 8, 96⟩,
  ⟨235, 162, 6, 8, 92⟩,
  ⟨235, 168, 6, 8, 94⟩,
  ⟨235, 169, 6, 8, 100⟩,
  ⟨235, 170, 6, 8, 98⟩,
  ⟨236, 4, 8, 8, 42⟩,
  ⟨236, 8, 8, 6, 42⟩,
  ⟨236, 32, 8, 6, 42⟩,
  ⟨236, 36, 8, 8, 66⟩,
  ⟨236, 40, 8, 8, 68⟩,
  ⟨236, 64, 8, 8, 42⟩,
  ⟨236, 68, 6, 10, 64⟩,
  ⟨236, 72, 6, 8, 66⟩,
  ⟨236, 128, 8, 8, 42⟩,
  ⟨236, 132, 8, 8, 68⟩,
  ⟨236, 136, 8, 8, 66⟩,
  ⟨236, 160, 8, 8, 66⟩,
  ⟨236, 164, 8, 8, 78⟩,
  ⟨236, 168, 8, 8, 80⟩,
  ⟨237, 1, 8, 4, 48⟩,
  ⟨237, 4, 8, 6, 50⟩,
  ⟨237, 5, 6, 6, 82⟩,
  ⟨237, 8, 8, 6, 50⟩,
  ⟨237, 9, 6, 6, 80⟩,
  ⟨237, 32, 8, 6, 50⟩,
  ⟨237, 33, 6, 6, 80⟩,
  ⟨237, 36, 6, 8, 80⟩,
  ⟨237, 37, 6, 8, 94⟩,
  ⟨237, 40, 6, 8, 82⟩,
  ⟨237, 41, 6, 8, 96⟩,
  ⟨237, 64, 6, 8, 48⟩,
  ⟨237, 65, 6, 8, 74⟩,
  ⟨237, 68, 6, 8, 74⟩,
  ⟨237, 69, 6, 8, 90⟩,
  ⟨237, 72, 6, 8, 74⟩,
  ⟨237, 73, 6, 8, 88⟩,
  ⟨237, 128, 8, 6, 50⟩,
  ⟨237, 129, 6, 6, 82⟩,
  ⟨237, 132, 6, 8, 80⟩,
  ⟨237, 133, 6, 8, 96⟩,
  ⟨237, 136, 6, 8, 80⟩,
  ⟨237, 137, 6, 8, 94⟩,
  ⟨237, 160, 6, 8, 80⟩,
  ⟨237, 161, 6, 8, 94⟩,
  ⟨237, 164, 6, 8, 92⟩,
  ⟨237, 165, 6, 8, 98⟩,
  ⟨237, 168, 6, 8, 96⟩,
  ⟨237, 169, 6, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range235Keys : erdos1011PriceS10A5L9Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range235Domain 235 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range235Keys erdos1011PriceS10A5L9Range235Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range235
