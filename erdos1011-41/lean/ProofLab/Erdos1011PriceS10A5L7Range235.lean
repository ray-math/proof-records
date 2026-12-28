import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range235Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 8, 8, 54⟩,
  ⟨235, 2, 8, 6, 54⟩,
  ⟨235, 8, 8, 4, 52⟩,
  ⟨235, 9, 8, 8, 86⟩,
  ⟨235, 10, 8, 6, 86⟩,
  ⟨235, 32, 8, 6, 54⟩,
  ⟨235, 33, 8, 8, 88⟩,
  ⟨235, 34, 8, 8, 86⟩,
  ⟨235, 40, 8, 6, 86⟩,
  ⟨235, 41, 8, 8, 106⟩,
  ⟨235, 42, 8, 8, 104⟩,
  ⟨235, 64, 8, 8, 54⟩,
  ⟨235, 66, 8, 8, 88⟩,
  ⟨235, 72, 8, 8, 86⟩,
  ⟨235, 74, 8, 8, 106⟩,
  ⟨235, 128, 8, 8, 54⟩,
  ⟨235, 129, 6, 10, 84⟩,
  ⟨235, 130, 8, 8, 88⟩,
  ⟨235, 136, 8, 8, 86⟩,
  ⟨235, 137, 6, 10, 100⟩,
  ⟨235, 138, 8, 8, 106⟩,
  ⟨235, 160, 8, 8, 88⟩,
  ⟨235, 161, 6, 10, 98⟩,
  ⟨235, 162, 8, 10, 106⟩,
  ⟨235, 168, 8, 8, 106⟩,
  ⟨235, 169, 6, 10, 102⟩,
  ⟨235, 170, 8, 10, 108⟩,
  ⟨235, 192, 6, 10, 84⟩,
  ⟨235, 194, 6, 10, 98⟩,
  ⟨235, 200, 6, 10, 100⟩,
  ⟨235, 202, 6, 10, 102⟩,
  ⟨236, 4, 8, 8, 48⟩,
  ⟨236, 8, 8, 8, 48⟩,
  ⟨236, 32, 8, 8, 48⟩,
  ⟨236, 36, 8, 8, 74⟩,
  ⟨236, 40, 8, 8, 76⟩,
  ⟨236, 64, 8, 8, 48⟩,
  ⟨236, 68, 8, 10, 72⟩,
  ⟨236, 72, 8, 8, 74⟩,
  ⟨236, 128, 8, 10, 46⟩,
  ⟨236, 132, 8, 10, 70⟩,
  ⟨236, 136, 8, 10, 72⟩,
  ⟨236, 160, 8, 10, 72⟩,
  ⟨236, 164, 8, 10, 80⟩,
  ⟨236, 168, 8, 10, 82⟩,
  ⟨236, 192, 8, 10, 70⟩,
  ⟨236, 196, 6, 10, 74⟩,
  ⟨236, 200, 8, 10, 80⟩,
  ⟨237, 1, 8, 6, 52⟩,
  ⟨237, 4, 8, 6, 52⟩,
  ⟨237, 5, 8, 8, 86⟩,
  ⟨237, 8, 8, 6, 52⟩,
  ⟨237, 9, 8, 8, 84⟩,
  ⟨237, 32, 8, 6, 52⟩,
  ⟨237, 33, 8, 8, 84⟩,
  ⟨237, 36, 8, 8, 84⟩,
  ⟨237, 37, 8, 8, 104⟩,
  ⟨237, 40, 8, 8, 86⟩,
  ⟨237, 41, 8, 8, 104⟩,
  ⟨237, 64, 8, 8, 52⟩,
  ⟨237, 68, 6, 8, 86⟩,
  ⟨237, 72, 6, 8, 86⟩,
  ⟨237, 128, 8, 8, 52⟩,
  ⟨237, 129, 6, 8, 86⟩,
  ⟨237, 132, 6, 8, 86⟩,
  ⟨237, 133, 6, 10, 100⟩,
  ⟨237, 136, 6, 8, 86⟩,
  ⟨237, 137, 6, 10, 100⟩,
  ⟨237, 160, 6, 8, 86⟩,
  ⟨237, 161, 6, 10, 100⟩,
  ⟨237, 164, 6, 10, 100⟩,
  ⟨237, 165, 6, 10, 102⟩,
  ⟨237, 168, 6, 10, 100⟩,
  ⟨237, 169, 6, 10, 102⟩,
  ⟨237, 192, 6, 10, 76⟩,
  ⟨237, 196, 6, 10, 90⟩,
  ⟨237, 200, 6, 10, 90⟩]

theorem erdos1011PriceS10A5L7Range235Keys : erdos1011PriceS10A5L7Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range235Domain 235 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range235Keys erdos1011PriceS10A5L7Range235Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range235
