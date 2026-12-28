import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range217Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range217Table : List Erdos1011PriceWitness := [
  ⟨217, 1, 10, 8, 50⟩,
  ⟨217, 8, 10, 8, 50⟩,
  ⟨217, 9, 8, 10, 80⟩,
  ⟨217, 16, 10, 10, 50⟩,
  ⟨217, 64, 10, 10, 50⟩,
  ⟨217, 65, 8, 10, 78⟩,
  ⟨217, 72, 8, 10, 78⟩,
  ⟨217, 73, 8, 10, 86⟩,
  ⟨217, 80, 8, 10, 76⟩,
  ⟨217, 128, 10, 10, 50⟩,
  ⟨217, 129, 8, 10, 78⟩,
  ⟨217, 136, 8, 10, 78⟩,
  ⟨217, 137, 8, 10, 86⟩,
  ⟨217, 144, 8, 10, 76⟩,
  ⟨217, 192, 8, 10, 76⟩,
  ⟨217, 193, 8, 10, 84⟩,
  ⟨217, 200, 8, 10, 84⟩,
  ⟨217, 201, 8, 10, 76⟩,
  ⟨217, 208, 8, 10, 82⟩,
  ⟨218, 2, 10, 6, 48⟩,
  ⟨218, 8, 10, 8, 50⟩,
  ⟨218, 10, 10, 8, 80⟩,
  ⟨218, 16, 10, 8, 50⟩,
  ⟨218, 18, 10, 8, 80⟩,
  ⟨218, 64, 10, 10, 50⟩,
  ⟨218, 66, 10, 10, 80⟩,
  ⟨218, 72, 8, 10, 80⟩,
  ⟨218, 74, 8, 10, 90⟩,
  ⟨218, 80, 8, 10, 80⟩,
  ⟨218, 82, 8, 10, 90⟩,
  ⟨218, 128, 10, 10, 50⟩,
  ⟨218, 130, 10, 10, 80⟩,
  ⟨218, 136, 8, 10, 80⟩,
  ⟨218, 138, 8, 10, 90⟩,
  ⟨218, 144, 8, 10, 80⟩,
  ⟨218, 146, 8, 10, 90⟩,
  ⟨218, 192, 8, 10, 72⟩,
  ⟨218, 194, 8, 10, 82⟩,
  ⟨218, 200, 6, 10, 80⟩,
  ⟨218, 202, 8, 10, 74⟩,
  ⟨218, 208, 6, 10, 80⟩,
  ⟨218, 210, 8, 10, 74⟩,
  ⟨219, 1, 8, 8, 56⟩,
  ⟨219, 2, 8, 6, 56⟩,
  ⟨219, 8, 8, 6, 56⟩,
  ⟨219, 9, 8, 8, 90⟩,
  ⟨219, 10, 8, 8, 90⟩,
  ⟨219, 16, 8, 8, 56⟩,
  ⟨219, 18, 8, 8, 90⟩,
  ⟨219, 64, 8, 8, 56⟩,
  ⟨219, 65, 8, 10, 88⟩,
  ⟨219, 66, 8, 8, 90⟩,
  ⟨219, 72, 8, 8, 90⟩,
  ⟨219, 73, 8, 10, 106⟩,
  ⟨219, 74, 8, 10, 108⟩,
  ⟨219, 80, 8, 10, 88⟩,
  ⟨219, 82, 8, 10, 106⟩,
  ⟨219, 128, 8, 8, 56⟩,
  ⟨219, 129, 8, 10, 88⟩,
  ⟨219, 130, 8, 8, 90⟩,
  ⟨219, 136, 8, 8, 90⟩,
  ⟨219, 137, 8, 10, 106⟩,
  ⟨219, 138, 8, 10, 108⟩,
  ⟨219, 144, 8, 10, 88⟩,
  ⟨219, 146, 8, 10, 106⟩,
  ⟨219, 192, 8, 10, 88⟩,
  ⟨219, 193, 6, 10, 100⟩,
  ⟨219, 194, 8, 10, 106⟩,
  ⟨219, 200, 8, 10, 106⟩,
  ⟨219, 201, 6, 10, 102⟩,
  ⟨219, 202, 8, 10, 108⟩,
  ⟨219, 208, 6, 10, 100⟩,
  ⟨219, 210, 6, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range217Keys : erdos1011PriceS10A5L5Range217Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range217Domain 217 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range217Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range217Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range217 {R J : Nat}
    (hR : 217 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range217Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range217Keys erdos1011PriceS10A5L5Range217Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range217
