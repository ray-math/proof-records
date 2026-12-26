import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range214Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 10, 8, 50⟩,
  ⟨214, 4, 10, 8, 50⟩,
  ⟨214, 16, 10, 6, 48⟩,
  ⟨214, 18, 10, 8, 80⟩,
  ⟨214, 20, 10, 8, 80⟩,
  ⟨214, 64, 10, 10, 50⟩,
  ⟨214, 66, 8, 10, 80⟩,
  ⟨214, 68, 8, 10, 80⟩,
  ⟨214, 80, 10, 10, 80⟩,
  ⟨214, 82, 8, 10, 90⟩,
  ⟨214, 84, 8, 10, 90⟩,
  ⟨214, 128, 10, 10, 50⟩,
  ⟨214, 130, 8, 10, 80⟩,
  ⟨214, 132, 8, 10, 80⟩,
  ⟨214, 144, 10, 10, 80⟩,
  ⟨214, 146, 8, 10, 90⟩,
  ⟨214, 148, 8, 10, 90⟩,
  ⟨214, 192, 8, 10, 72⟩,
  ⟨214, 194, 6, 10, 80⟩,
  ⟨214, 196, 6, 10, 80⟩,
  ⟨214, 208, 8, 10, 82⟩,
  ⟨214, 210, 8, 10, 74⟩,
  ⟨214, 212, 8, 10, 74⟩,
  ⟨215, 1, 8, 8, 56⟩,
  ⟨215, 2, 8, 8, 56⟩,
  ⟨215, 4, 8, 6, 56⟩,
  ⟨215, 5, 8, 8, 90⟩,
  ⟨215, 16, 8, 6, 56⟩,
  ⟨215, 18, 8, 8, 90⟩,
  ⟨215, 20, 8, 8, 90⟩,
  ⟨215, 64, 8, 8, 56⟩,
  ⟨215, 65, 8, 10, 88⟩,
  ⟨215, 66, 8, 10, 88⟩,
  ⟨215, 68, 8, 8, 90⟩,
  ⟨215, 69, 8, 10, 106⟩,
  ⟨215, 80, 8, 8, 90⟩,
  ⟨215, 82, 8, 10, 106⟩,
  ⟨215, 84, 8, 10, 108⟩,
  ⟨215, 128, 8, 8, 56⟩,
  ⟨215, 129, 8, 10, 88⟩,
  ⟨215, 130, 8, 10, 88⟩,
  ⟨215, 132, 8, 8, 90⟩,
  ⟨215, 133, 8, 10, 106⟩,
  ⟨215, 144, 8, 8, 90⟩,
  ⟨215, 146, 8, 10, 106⟩,
  ⟨215, 148, 8, 10, 108⟩,
  ⟨215, 192, 8, 10, 88⟩,
  ⟨215, 193, 6, 10, 100⟩,
  ⟨215, 194, 6, 10, 100⟩,
  ⟨215, 196, 8, 10, 106⟩,
  ⟨215, 197, 6, 10, 102⟩,
  ⟨215, 208, 8, 10, 106⟩,
  ⟨215, 210, 6, 10, 102⟩,
  ⟨215, 212, 8, 10, 108⟩,
  ⟨216, 8, 10, 10, 40⟩,
  ⟨216, 16, 10, 10, 40⟩,
  ⟨216, 64, 10, 10, 40⟩,
  ⟨216, 72, 10, 10, 60⟩,
  ⟨216, 80, 10, 10, 60⟩,
  ⟨216, 128, 10, 10, 40⟩,
  ⟨216, 136, 10, 10, 60⟩,
  ⟨216, 144, 10, 10, 60⟩,
  ⟨216, 192, 8, 10, 60⟩,
  ⟨216, 200, 8, 10, 58⟩,
  ⟨216, 208, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range214Keys : erdos1011PriceS10A5L5Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range214Domain 214 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range214Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 217) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range214Keys erdos1011PriceS10A5L5Range214Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range214
