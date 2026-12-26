import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range235Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 8, 6, 54⟩,
  ⟨235, 2, 8, 6, 54⟩,
  ⟨235, 8, 8, 4, 52⟩,
  ⟨235, 9, 8, 6, 86⟩,
  ⟨235, 10, 8, 6, 86⟩,
  ⟨235, 32, 8, 8, 54⟩,
  ⟨235, 33, 8, 8, 88⟩,
  ⟨235, 34, 8, 8, 88⟩,
  ⟨235, 40, 8, 8, 86⟩,
  ⟨235, 41, 8, 8, 106⟩,
  ⟨235, 42, 8, 8, 106⟩,
  ⟨235, 64, 8, 8, 54⟩,
  ⟨235, 65, 8, 8, 88⟩,
  ⟨235, 66, 8, 8, 88⟩,
  ⟨235, 72, 8, 8, 86⟩,
  ⟨235, 73, 8, 8, 106⟩,
  ⟨235, 74, 8, 8, 106⟩,
  ⟨235, 96, 6, 10, 84⟩,
  ⟨235, 97, 6, 10, 98⟩,
  ⟨235, 98, 6, 10, 98⟩,
  ⟨235, 104, 6, 10, 100⟩,
  ⟨235, 105, 6, 10, 102⟩,
  ⟨235, 106, 6, 10, 102⟩,
  ⟨235, 128, 8, 8, 54⟩,
  ⟨235, 129, 8, 8, 88⟩,
  ⟨235, 130, 8, 8, 88⟩,
  ⟨235, 136, 8, 8, 86⟩,
  ⟨235, 137, 8, 8, 106⟩,
  ⟨235, 138, 8, 8, 106⟩,
  ⟨235, 160, 6, 10, 84⟩,
  ⟨235, 161, 6, 10, 98⟩,
  ⟨235, 162, 6, 10, 98⟩,
  ⟨235, 168, 6, 10, 100⟩,
  ⟨235, 169, 6, 10, 102⟩,
  ⟨235, 170, 6, 10, 102⟩,
  ⟨235, 192, 6, 10, 84⟩,
  ⟨235, 193, 6, 10, 98⟩,
  ⟨235, 194, 6, 10, 98⟩,
  ⟨235, 200, 6, 10, 100⟩,
  ⟨235, 201, 6, 10, 102⟩,
  ⟨235, 202, 6, 10, 102⟩,
  ⟨235, 224, 4, 10, 88⟩,
  ⟨235, 225, 4, 10, 84⟩,
  ⟨235, 226, 4, 10, 84⟩,
  ⟨235, 232, 4, 10, 92⟩,
  ⟨235, 233, 4, 10, 80⟩,
  ⟨235, 234, 4, 10, 80⟩,
  ⟨236, 4, 8, 8, 46⟩,
  ⟨236, 8, 8, 8, 46⟩,
  ⟨236, 32, 8, 8, 46⟩,
  ⟨236, 36, 8, 10, 72⟩,
  ⟨236, 40, 8, 10, 72⟩,
  ⟨236, 64, 8, 8, 46⟩,
  ⟨236, 68, 8, 10, 72⟩,
  ⟨236, 72, 8, 10, 72⟩,
  ⟨236, 96, 8, 10, 70⟩,
  ⟨236, 100, 8, 10, 80⟩,
  ⟨236, 104, 8, 10, 80⟩,
  ⟨236, 128, 8, 8, 46⟩,
  ⟨236, 132, 8, 10, 72⟩,
  ⟨236, 136, 8, 10, 72⟩,
  ⟨236, 160, 8, 10, 70⟩,
  ⟨236, 164, 8, 10, 80⟩,
  ⟨236, 168, 8, 10, 80⟩,
  ⟨236, 192, 8, 10, 70⟩,
  ⟨236, 196, 8, 10, 80⟩,
  ⟨236, 200, 8, 10, 80⟩,
  ⟨236, 224, 6, 10, 74⟩,
  ⟨236, 228, 6, 10, 68⟩,
  ⟨236, 232, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L5Range235Keys : erdos1011PriceS10A5L5Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range235Domain 235 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 237) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range235Keys erdos1011PriceS10A5L5Range235Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range235
