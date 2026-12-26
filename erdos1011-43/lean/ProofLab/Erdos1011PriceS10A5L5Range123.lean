import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range123Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range123Table : List Erdos1011PriceWitness := [
  ⟨123, 1, 8, 8, 56⟩,
  ⟨123, 2, 8, 6, 56⟩,
  ⟨123, 8, 8, 6, 56⟩,
  ⟨123, 9, 8, 8, 90⟩,
  ⟨123, 10, 8, 8, 90⟩,
  ⟨123, 16, 8, 8, 56⟩,
  ⟨123, 18, 8, 8, 90⟩,
  ⟨123, 32, 8, 8, 56⟩,
  ⟨123, 33, 8, 10, 88⟩,
  ⟨123, 34, 8, 8, 90⟩,
  ⟨123, 40, 8, 8, 90⟩,
  ⟨123, 41, 8, 10, 106⟩,
  ⟨123, 42, 8, 10, 108⟩,
  ⟨123, 48, 8, 10, 88⟩,
  ⟨123, 50, 8, 10, 106⟩,
  ⟨123, 64, 8, 8, 56⟩,
  ⟨123, 65, 8, 10, 88⟩,
  ⟨123, 66, 8, 8, 90⟩,
  ⟨123, 72, 8, 8, 90⟩,
  ⟨123, 73, 8, 10, 106⟩,
  ⟨123, 74, 8, 10, 108⟩,
  ⟨123, 80, 8, 10, 88⟩,
  ⟨123, 82, 8, 10, 106⟩,
  ⟨123, 96, 8, 10, 88⟩,
  ⟨123, 97, 6, 10, 100⟩,
  ⟨123, 98, 8, 10, 106⟩,
  ⟨123, 104, 8, 10, 106⟩,
  ⟨123, 105, 6, 10, 102⟩,
  ⟨123, 106, 8, 10, 108⟩,
  ⟨123, 112, 6, 10, 100⟩,
  ⟨123, 114, 6, 10, 102⟩,
  ⟨124, 4, 10, 8, 50⟩,
  ⟨124, 8, 10, 10, 50⟩,
  ⟨124, 16, 10, 8, 50⟩,
  ⟨124, 20, 8, 10, 80⟩,
  ⟨124, 32, 10, 10, 50⟩,
  ⟨124, 36, 8, 10, 78⟩,
  ⟨124, 40, 8, 10, 76⟩,
  ⟨124, 48, 8, 10, 78⟩,
  ⟨124, 52, 8, 10, 86⟩,
  ⟨124, 64, 10, 10, 50⟩,
  ⟨124, 68, 8, 10, 78⟩,
  ⟨124, 72, 8, 10, 76⟩,
  ⟨124, 80, 8, 10, 78⟩,
  ⟨124, 84, 8, 10, 86⟩,
  ⟨124, 96, 8, 10, 76⟩,
  ⟨124, 100, 8, 10, 84⟩,
  ⟨124, 104, 8, 10, 82⟩,
  ⟨124, 112, 8, 10, 84⟩,
  ⟨124, 116, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range123Keys : erdos1011PriceS10A5L5Range123Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range123Domain 123 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range123Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range123Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range123 {R J : Nat}
    (hR : 123 ≤ R ∧ R < 125) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range123Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range123Keys erdos1011PriceS10A5L5Range123Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range123
