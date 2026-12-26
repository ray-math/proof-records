import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range92Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range92Table : List Erdos1011PriceWitness := [
  ⟨92, 4, 10, 10, 40⟩,
  ⟨92, 8, 10, 10, 40⟩,
  ⟨92, 16, 10, 10, 40⟩,
  ⟨92, 20, 10, 10, 60⟩,
  ⟨92, 64, 10, 8, 40⟩,
  ⟨92, 68, 10, 10, 60⟩,
  ⟨92, 72, 10, 10, 60⟩,
  ⟨92, 80, 10, 10, 60⟩,
  ⟨92, 84, 10, 10, 60⟩,
  ⟨93, 1, 10, 8, 50⟩,
  ⟨93, 4, 10, 8, 50⟩,
  ⟨93, 5, 10, 10, 80⟩,
  ⟨93, 8, 8, 10, 50⟩,
  ⟨93, 9, 8, 10, 74⟩,
  ⟨93, 16, 10, 8, 50⟩,
  ⟨93, 17, 10, 10, 80⟩,
  ⟨93, 20, 10, 10, 80⟩,
  ⟨93, 21, 8, 10, 90⟩,
  ⟨93, 64, 10, 8, 50⟩,
  ⟨93, 68, 10, 10, 80⟩,
  ⟨93, 72, 8, 10, 74⟩,
  ⟨93, 80, 10, 10, 80⟩,
  ⟨93, 84, 8, 10, 90⟩,
  ⟨94, 2, 10, 8, 50⟩,
  ⟨94, 4, 10, 10, 50⟩,
  ⟨94, 8, 10, 10, 50⟩,
  ⟨94, 10, 8, 10, 80⟩,
  ⟨94, 16, 10, 8, 50⟩,
  ⟨94, 18, 10, 10, 80⟩,
  ⟨94, 20, 8, 10, 80⟩,
  ⟨94, 64, 10, 6, 48⟩,
  ⟨94, 66, 10, 8, 80⟩,
  ⟨94, 68, 10, 10, 80⟩,
  ⟨94, 72, 10, 10, 80⟩,
  ⟨94, 74, 8, 10, 90⟩,
  ⟨94, 80, 10, 8, 80⟩,
  ⟨94, 82, 10, 10, 90⟩,
  ⟨94, 84, 8, 10, 90⟩,
  ⟨95, 1, 8, 8, 56⟩,
  ⟨95, 2, 8, 8, 56⟩,
  ⟨95, 4, 8, 8, 56⟩,
  ⟨95, 5, 8, 10, 88⟩,
  ⟨95, 8, 8, 8, 56⟩,
  ⟨95, 9, 8, 10, 88⟩,
  ⟨95, 10, 8, 10, 88⟩,
  ⟨95, 16, 8, 6, 56⟩,
  ⟨95, 17, 8, 8, 90⟩,
  ⟨95, 18, 8, 8, 90⟩,
  ⟨95, 20, 8, 8, 90⟩,
  ⟨95, 21, 8, 10, 106⟩,
  ⟨95, 64, 8, 6, 56⟩,
  ⟨95, 66, 8, 8, 90⟩,
  ⟨95, 68, 8, 8, 90⟩,
  ⟨95, 72, 8, 8, 90⟩,
  ⟨95, 74, 8, 10, 106⟩,
  ⟨95, 80, 8, 8, 90⟩,
  ⟨95, 82, 8, 10, 108⟩,
  ⟨95, 84, 8, 10, 108⟩,
  ⟨96, 32, 10, 10, 20⟩,
  ⟨96, 64, 10, 10, 20⟩,
  ⟨97, 1, 10, 10, 30⟩,
  ⟨97, 32, 10, 10, 30⟩,
  ⟨97, 33, 10, 10, 40⟩,
  ⟨97, 64, 10, 10, 30⟩,
  ⟨98, 2, 10, 10, 30⟩,
  ⟨98, 32, 10, 10, 30⟩,
  ⟨98, 34, 10, 10, 40⟩,
  ⟨98, 64, 10, 10, 30⟩,
  ⟨98, 66, 10, 10, 40⟩,
  ⟨99, 1, 10, 10, 40⟩,
  ⟨99, 2, 10, 10, 40⟩,
  ⟨99, 32, 10, 10, 40⟩,
  ⟨99, 33, 10, 10, 60⟩,
  ⟨99, 34, 10, 10, 60⟩,
  ⟨99, 64, 10, 10, 40⟩,
  ⟨99, 66, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L7Range92Keys : erdos1011PriceS10A5L7Range92Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range92Domain 92 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range92Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range92Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range92 {R J : Nat}
    (hR : 92 ≤ R ∧ R < 100) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range92Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range92Keys erdos1011PriceS10A5L7Range92Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range92
