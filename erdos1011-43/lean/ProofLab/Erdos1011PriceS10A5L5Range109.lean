import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range109Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 10, 6, 48⟩,
  ⟨109, 4, 10, 8, 50⟩,
  ⟨109, 5, 10, 8, 80⟩,
  ⟨109, 8, 10, 8, 50⟩,
  ⟨109, 9, 10, 8, 80⟩,
  ⟨109, 32, 10, 10, 50⟩,
  ⟨109, 33, 10, 10, 80⟩,
  ⟨109, 36, 8, 10, 80⟩,
  ⟨109, 37, 8, 10, 90⟩,
  ⟨109, 40, 8, 10, 80⟩,
  ⟨109, 41, 8, 10, 90⟩,
  ⟨109, 64, 10, 10, 50⟩,
  ⟨109, 65, 10, 10, 80⟩,
  ⟨109, 68, 8, 10, 80⟩,
  ⟨109, 69, 8, 10, 90⟩,
  ⟨109, 72, 8, 10, 80⟩,
  ⟨109, 73, 8, 10, 90⟩,
  ⟨109, 96, 8, 10, 72⟩,
  ⟨109, 97, 8, 10, 82⟩,
  ⟨109, 100, 6, 10, 80⟩,
  ⟨109, 101, 8, 10, 74⟩,
  ⟨109, 104, 6, 10, 80⟩,
  ⟨109, 105, 8, 10, 74⟩,
  ⟨110, 2, 10, 8, 50⟩,
  ⟨110, 4, 10, 10, 50⟩,
  ⟨110, 8, 10, 8, 50⟩,
  ⟨110, 10, 8, 10, 80⟩,
  ⟨110, 32, 10, 10, 50⟩,
  ⟨110, 34, 8, 10, 78⟩,
  ⟨110, 36, 8, 10, 76⟩,
  ⟨110, 40, 8, 10, 78⟩,
  ⟨110, 42, 8, 10, 86⟩,
  ⟨110, 64, 10, 10, 50⟩,
  ⟨110, 66, 8, 10, 78⟩,
  ⟨110, 68, 8, 10, 76⟩,
  ⟨110, 72, 8, 10, 78⟩,
  ⟨110, 74, 8, 10, 86⟩,
  ⟨110, 96, 8, 10, 76⟩,
  ⟨110, 98, 8, 10, 84⟩,
  ⟨110, 100, 8, 10, 82⟩,
  ⟨110, 104, 8, 10, 84⟩,
  ⟨110, 106, 8, 10, 76⟩,
  ⟨111, 1, 8, 6, 56⟩,
  ⟨111, 2, 8, 8, 56⟩,
  ⟨111, 4, 8, 8, 56⟩,
  ⟨111, 5, 8, 8, 90⟩,
  ⟨111, 8, 8, 6, 56⟩,
  ⟨111, 9, 8, 8, 90⟩,
  ⟨111, 10, 8, 8, 90⟩,
  ⟨111, 32, 8, 8, 56⟩,
  ⟨111, 33, 8, 8, 90⟩,
  ⟨111, 34, 8, 10, 88⟩,
  ⟨111, 36, 8, 10, 88⟩,
  ⟨111, 37, 8, 10, 106⟩,
  ⟨111, 40, 8, 8, 90⟩,
  ⟨111, 41, 8, 10, 108⟩,
  ⟨111, 42, 8, 10, 106⟩,
  ⟨111, 64, 8, 8, 56⟩,
  ⟨111, 65, 8, 8, 90⟩,
  ⟨111, 66, 8, 10, 88⟩,
  ⟨111, 68, 8, 10, 88⟩,
  ⟨111, 69, 8, 10, 106⟩,
  ⟨111, 72, 8, 8, 90⟩,
  ⟨111, 73, 8, 10, 108⟩,
  ⟨111, 74, 8, 10, 106⟩,
  ⟨111, 96, 8, 10, 88⟩,
  ⟨111, 97, 8, 10, 106⟩,
  ⟨111, 98, 6, 10, 100⟩,
  ⟨111, 100, 6, 10, 100⟩,
  ⟨111, 101, 6, 10, 102⟩,
  ⟨111, 104, 8, 10, 106⟩,
  ⟨111, 105, 8, 10, 108⟩,
  ⟨111, 106, 6, 10, 102⟩,
  ⟨112, 16, 10, 10, 30⟩,
  ⟨112, 32, 10, 10, 30⟩,
  ⟨112, 48, 10, 10, 40⟩,
  ⟨112, 64, 10, 10, 30⟩,
  ⟨112, 80, 10, 10, 40⟩,
  ⟨112, 96, 8, 10, 40⟩,
  ⟨112, 112, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range109Keys : erdos1011PriceS10A5L5Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range109Domain 109 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range109Keys erdos1011PriceS10A5L5Range109Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range109
