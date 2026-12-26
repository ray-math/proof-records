import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range115Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 10, 10, 50⟩,
  ⟨115, 2, 10, 8, 50⟩,
  ⟨115, 16, 10, 8, 50⟩,
  ⟨115, 17, 8, 10, 78⟩,
  ⟨115, 18, 8, 10, 80⟩,
  ⟨115, 32, 10, 10, 50⟩,
  ⟨115, 33, 8, 10, 76⟩,
  ⟨115, 34, 8, 10, 78⟩,
  ⟨115, 64, 10, 10, 50⟩,
  ⟨115, 66, 8, 10, 78⟩,
  ⟨115, 80, 8, 10, 78⟩,
  ⟨115, 82, 8, 10, 86⟩,
  ⟨116, 4, 10, 8, 40⟩,
  ⟨116, 16, 10, 10, 40⟩,
  ⟨116, 20, 10, 10, 60⟩,
  ⟨116, 32, 10, 10, 40⟩,
  ⟨116, 36, 10, 10, 60⟩,
  ⟨116, 64, 10, 10, 40⟩,
  ⟨116, 68, 10, 10, 60⟩,
  ⟨116, 80, 10, 10, 60⟩,
  ⟨116, 84, 10, 10, 60⟩,
  ⟨117, 1, 10, 8, 50⟩,
  ⟨117, 4, 10, 6, 48⟩,
  ⟨117, 5, 10, 8, 80⟩,
  ⟨117, 16, 10, 8, 50⟩,
  ⟨117, 17, 10, 10, 80⟩,
  ⟨117, 20, 10, 8, 80⟩,
  ⟨117, 21, 10, 10, 90⟩,
  ⟨117, 32, 10, 10, 50⟩,
  ⟨117, 33, 8, 10, 80⟩,
  ⟨117, 36, 10, 10, 80⟩,
  ⟨117, 37, 8, 10, 90⟩,
  ⟨117, 64, 10, 10, 50⟩,
  ⟨117, 68, 10, 10, 80⟩,
  ⟨117, 80, 8, 10, 80⟩,
  ⟨117, 84, 8, 10, 90⟩,
  ⟨118, 2, 10, 8, 50⟩,
  ⟨118, 4, 10, 8, 50⟩,
  ⟨118, 16, 10, 8, 50⟩,
  ⟨118, 18, 10, 10, 80⟩,
  ⟨118, 20, 10, 10, 80⟩,
  ⟨118, 32, 8, 10, 50⟩,
  ⟨118, 34, 8, 10, 74⟩,
  ⟨118, 36, 8, 10, 74⟩,
  ⟨118, 64, 10, 8, 50⟩,
  ⟨118, 66, 10, 10, 80⟩,
  ⟨118, 68, 10, 10, 80⟩,
  ⟨118, 80, 10, 10, 80⟩,
  ⟨118, 82, 8, 10, 90⟩,
  ⟨118, 84, 8, 10, 90⟩,
  ⟨119, 1, 8, 8, 56⟩,
  ⟨119, 2, 8, 8, 56⟩,
  ⟨119, 4, 8, 6, 56⟩,
  ⟨119, 5, 8, 8, 90⟩,
  ⟨119, 16, 8, 6, 56⟩,
  ⟨119, 17, 8, 8, 90⟩,
  ⟨119, 18, 8, 8, 90⟩,
  ⟨119, 20, 8, 8, 90⟩,
  ⟨119, 21, 8, 10, 108⟩,
  ⟨119, 32, 8, 8, 56⟩,
  ⟨119, 33, 8, 10, 88⟩,
  ⟨119, 34, 8, 10, 88⟩,
  ⟨119, 36, 8, 8, 90⟩,
  ⟨119, 37, 8, 10, 106⟩,
  ⟨119, 64, 8, 8, 56⟩,
  ⟨119, 66, 8, 10, 88⟩,
  ⟨119, 68, 8, 8, 90⟩,
  ⟨119, 80, 8, 8, 90⟩,
  ⟨119, 82, 8, 10, 106⟩,
  ⟨119, 84, 8, 10, 108⟩,
  ⟨120, 8, 10, 10, 40⟩,
  ⟨120, 16, 10, 10, 40⟩,
  ⟨120, 32, 10, 10, 40⟩,
  ⟨120, 40, 10, 10, 60⟩,
  ⟨120, 64, 10, 10, 40⟩,
  ⟨120, 72, 10, 10, 60⟩,
  ⟨120, 80, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L7Range115Keys : erdos1011PriceS10A5L7Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range115Domain 115 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range115Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 121) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range115Keys erdos1011PriceS10A5L7Range115Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range115
